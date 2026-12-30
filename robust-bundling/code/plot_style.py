"""Default figure style for papers: colours, fonts and axes.

    import plot_style as ps
    ps.use()                                   # once, before plotting
    ax.plot(x, y, color=ps.BLUE)               # line colours for lines and markers
    ax.bar(x, y, color=ps.YELLOW_FILL, edgecolor=ps.OCHRE)
    ax.text(x, y, "label", color=ps.OCHRE_TEXT)
    ps.save(fig, "figures/name.pdf")

line: lines, markers, outlines; fill: bars and areas; light: shaded regions; text: labels.
The straw yellow is never used for lines or text; its line and text shades are darker ochres.
"""
import atexit
from pathlib import Path
from tempfile import TemporaryDirectory

BLUE, OCHRE, GREY = "#6694BA", "#A28E2B", "#6F6D6E"                  # line
BLUE_TEXT, OCHRE_TEXT, GREY_TEXT = "#4979A2", "#847323", "#6F6D6E"   # text
BLUE_FILL, YELLOW_FILL, GREY_FILL = "#6A96BC", "#D4C05C", "#6F6D6E"  # fill
BLUE_LIGHT, YELLOW_LIGHT, GREY_LIGHT = "#CBDAE8", "#EEE6BE", "#D4D3D3"  # light
INK, MUTED, RULE = "#2B2B2B", "#6B6B6B", "#BFBFBF"
SANS = ["Helvetica", "Nimbus Sans", "Arial", "DejaVu Sans"]  # Nimbus Sans: free Helvetica clone


def ink_rc():
    """rcParams that draw axes, ticks and text in the ink colour."""
    return {"text.color": INK, "axes.edgecolor": INK, "axes.labelcolor": INK,
            "xtick.color": INK, "ytick.color": INK}


def sans_rc():
    """rcParams for sans-serif text."""
    return {"font.family": "sans-serif", "font.sans-serif": list(SANS),
            "mathtext.fontset": "dejavusans"}


def use():
    """Apply the style. Sizes suit a figure drawn 8.8 in wide and set at .95 of the text width."""
    import matplotlib.pyplot as plt
    from cycler import cycler
    plt.rcParams.update({
        "font.size": 11, "axes.labelsize": 11, "axes.titlesize": 11.5,
        "xtick.labelsize": 10, "ytick.labelsize": 10, "legend.fontsize": 10,
        "axes.spines.top": False, "axes.spines.right": False, "axes.grid": False,
        "axes.linewidth": .65, "lines.linewidth": 2, "legend.frameon": False,
        "axes.prop_cycle": cycler(color=[BLUE, OCHRE, GREY]) + cycler(linestyle=["-", "--", "-."]),
        "savefig.bbox": "tight", "savefig.pad_inches": .035, "pdf.fonttype": 42,
        **ink_rc(), **sans_rc()})
    _embeddable_sans()


def save(fig, path):
    """Save without a creation date, so an unchanged figure gives an unchanged file."""
    path = Path(path)
    path.parent.mkdir(parents=True, exist_ok=True)
    fig.savefig(path, metadata={"CreationDate": None} if path.suffix == ".pdf" else None)


def _embeddable_sans():
    """Type 42 PDF text needs TrueType outlines. If the font found is an OpenType/CFF file
    (as Nimbus Sans is on Linux), use a converted temporary copy; nothing is installed."""
    from matplotlib import font_manager as fm
    source = Path(fm.findfont(fm.FontProperties(family=SANS)))
    if source.suffix.lower() != ".otf":
        return
    from fontTools.fontBuilder import FontBuilder
    from fontTools.pens.cu2quPen import Cu2QuPen
    from fontTools.pens.ttGlyphPen import TTGlyphPen
    from fontTools.ttLib import TTFont
    font = TTFont(source)
    if "CFF " not in font:
        return
    glyphs, outlines = font.getGlyphSet(), {}
    for name in font.getGlyphOrder():
        pen = TTGlyphPen(None)
        glyphs[name].draw(Cu2QuPen(pen, 0.3, reverse_direction=True))
        outlines[name] = pen.glyph()
    del font["CFF "]
    font.sfntVersion = "\x00\x01\x00\x00"
    builder = FontBuilder(font=font)
    builder.isTTF = True
    builder.setupGlyf(outlines)
    builder.setupMaxp()
    font["post"].formatType = 2.0
    font["post"].extraNames, font["post"].mapping = [], {}
    font["head"].glyphDataFormat = 0
    folder = TemporaryDirectory(prefix="plot_style_")
    atexit.register(folder.cleanup)
    target = Path(folder.name) / (source.stem + ".ttf")
    font.save(target)
    fm.fontManager.ttflist[:] = [f for f in fm.fontManager.ttflist
                                 if Path(f.fname).resolve() != source.resolve()]
    fm.fontManager.addfont(target)
