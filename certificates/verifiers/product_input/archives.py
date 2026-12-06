"""Locate the certificate archives that the product-input verifiers read.

Every archive is named by its path under `certificates/`, as in `manifest.json`.
"""
import gzip
from pathlib import Path

CERTIFICATES = Path(__file__).resolve().parents[2]


def path(name):
    """The location of the archive `name`, for example `d11_product/d11_w12_marked.jsonl.gz`."""
    return CERTIFICATES / name


def text(name):
    """The decompressed text of the archive `name`."""
    with gzip.open(path(name), "rt") as stream:
        return stream.read()
