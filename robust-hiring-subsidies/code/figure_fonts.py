"""Keep Nimbus Sans searchable in PDFs when only its OpenType/CFF file is installed."""
import atexit
from pathlib import Path
from tempfile import TemporaryDirectory
from matplotlib import font_manager as fm


def prepare_sans():
    """Return the sans-serif fallbacks used by the figures.

    Matplotlib's Type 42 PDF output expects TrueType outlines. For an OTF-only
    installation of Nimbus Sans, convert the cubic outlines in a temporary file.
    Nothing is installed into the system or written to the project.
    """
    choices = ["Helvetica", "Nimbus Sans", "Arial", "DejaVu Sans"]
    source = Path(fm.findfont(fm.FontProperties(family=choices)))
    if source.suffix.lower() != ".otf":
        return choices
    from fontTools.ttLib import TTFont
    from fontTools.fontBuilder import FontBuilder
    from fontTools.pens.cu2quPen import Cu2QuPen
    from fontTools.pens.ttGlyphPen import TTGlyphPen

    font = TTFont(source)
    if "CFF " not in font:
        return choices
    order = font.getGlyphOrder()
    glyphs = font.getGlyphSet()
    outlines = {}
    for name in order:
        path = TTGlyphPen(None)
        glyphs[name].draw(Cu2QuPen(path, 0.3, reverse_direction=True))
        outlines[name] = path.glyph()
    del font["CFF "]
    font.sfntVersion = "\x00\x01\x00\x00"
    builder = FontBuilder(font=font)
    builder.isTTF = True
    builder.setupGlyf(outlines)
    builder.setupMaxp()
    font["post"].formatType = 2.0
    font["post"].extraNames = []
    font["post"].mapping = {}
    font["head"].glyphDataFormat = 0
    temp_dir = TemporaryDirectory(prefix="hiring_font_")
    atexit.register(temp_dir.cleanup)
    target = Path(temp_dir.name) / (source.stem + ".ttf")
    font.save(target)
    fm.fontManager.ttflist[:] = [f for f in fm.fontManager.ttflist
                                if Path(f.fname).resolve() != source.resolve()]
    fm.fontManager.addfont(target)
    return choices
