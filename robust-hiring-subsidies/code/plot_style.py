"""Colours and fonts shared by the figure scripts.

line: lines, markers, outlines; fill: bars and areas; light: shaded regions; text: labels.
The straw yellow is never used for lines or text; its line and text shades are darker ochres.
"""
BLUE, OCHRE, GREY = "#6694BA", "#A28E2B", "#6F6D6E"            # line colours 1/2/3
BLUE_TEXT, OCHRE_TEXT, GREY_TEXT = "#4979A2", "#847323", "#6F6D6E"  # text colours 1/2/3
BLUE_FILL, YELLOW_FILL, GREY_FILL = "#6A96BC", "#D4C05C", "#6F6D6E"  # fill colours 1/2/3
BLUE_LIGHT, YELLOW_LIGHT, GREY_LIGHT = "#CBDAE8", "#EEE6BE", "#D4D3D3"  # light colours 1/2/3
INK, MUTED, RULE = "#2B2B2B", "#6B6B6B", "#BFBFBF"


def ink_rc():
    """rcParams that draw axes, ticks and text in the system's ink colour."""
    return {"text.color": INK, "axes.edgecolor": INK, "axes.labelcolor": INK,
            "xtick.color": INK, "ytick.color": INK}


def sans_rc():
    """Sans-serif text as in the design system: Helvetica, then Arial, then DejaVu Sans."""
    return {"font.family": "sans-serif", "font.sans-serif": ["Helvetica", "Arial", "DejaVu Sans"],
            "mathtext.fontset": "dejavusans"}

