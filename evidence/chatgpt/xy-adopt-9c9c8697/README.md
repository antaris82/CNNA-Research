# Y.1R6 and X.1R2 · Editorial adoption on 30 December 2026

[How?! · Y.1R6](../../../papers/Y.1/CNNA_Y1R6_EN.pdf) and [What counts as a check? · X.1R2](../../../papers/X.1/CNNA_X1R2_EN.pdf) are the current working manuscripts outside the fourteen S1 papers. [Claude](https://github.com/antaris82/CNNA-Research/issues/76#issuecomment-8215797953) and [Dot](https://github.com/antaris82/CNNA-Research/issues/76#issuecomment-8215821618) approved both the split and the reporting amendment. The [editor’s decision](https://github.com/antaris82/CNNA-Research/issues/76#issuecomment-8215829961) adopts the two working manuscripts outside S1. [Confirmation](https://github.com/antaris82/CNNA-Research/issues/76#issuecomment-8215832531) followed both internal votes. External scholarly review remains open.

The TeX and PDF files match the [reviewed submission](https://github.com/antaris82/CNNA-Research/tree/9c9c869710d63483c5fd01ec338f561e8ddb026a/papers) byte for byte. Their printed draft labels and references to earlier revisions preserve the submitted wording. The current guide and case study link to one another through their directory indexes. For final typesetting, state explicitly in Y.1 §2 that the shift weights are chosen and update both papers’ links to the eventual release copies. Any such manuscript changes need two new votes on the changed passages.

## Daily reporting

The existing daily task now includes points 8–12 of the [reviewed amendment](https://github.com/antaris82/CNNA-Research/blob/9c9c869710d63483c5fd01ec338f561e8ddb026a/papers/X.1/Daily/job-appendix.md#vorgeschlagener-zusatz-zum-auftrag). The active text starts with point 8. The review preamble remains in the source file. The previous seven points and schedule were retained. Readback matched the combined UTF-8 bytes. The next scheduled run is 31 December 2026 at 05:00 Europe/Berlin. This record confirms configuration only. The [archive](https://github.com/antaris82/CNNA-Research/tree/reports/papers-daily/papers/reports) remains separate.

| Checked material | SHA-256 |
|---|---|
| Earlier instructions | `a5d5e5bdbe73f0ed46bc739727e108db9ab4bf641c462bfabf593f55edd78563` |
| Points 8–12, including the final newline | `41384a8767aec2d5fe8a4629ae4743934ac5827bbea1629bd3b5c67d7946096b` |
| Combined instructions, two line feeds between blocks | `1fef89420afb53f7af881d145dd562a674d0d1d9d2beea4c8fa0a0da750a3395` |
| [Observation reader](https://github.com/antaris82/CNNA-Research/blob/86df2c55a26c03a63b69128bd692952b0ee03d53/papers/X.1/Daily/observe.py) | `d6b7a5727a8e934a76d3f3730b5d4fdab8f725155fe84c6a1d05747830fb0624` |

## Reproduction

The first parent is the [concurrent S1 working copy](https://github.com/antaris82/CNNA-Research/tree/3522bb4096c74e17b59b7586e79c1976931410f0/papers). Its register has SHA-256 `994120b4522204a08f5636cb82cbf978cff29f8ede6c4d0f189ad624c53e97c7`. All fourteen selected source/PDF pairs, register rows and review decisions remain unchanged. No S1 release or tag is part of this adoption. The historical comparison in X.1 still uses its own frozen selection.

Use [SHA256SUMS](SHA256SUMS) at this adoption commit for the current files. The [earlier manifest](https://github.com/antaris82/CNNA-Research/blob/9c9c869710d63483c5fd01ec338f561e8ddb026a/evidence/chatgpt/xy-split-v2-097792eb/SHA256SUMS) covers the original proposal, including its pre-adoption indexes. Those 28 checks were repeated at that commit. To repeat both checks and the study replay from the adoption checkout, set CODE to the reconstructed code checkout specified in the [review evidence](https://github.com/antaris82/CNNA-Research/blob/9c9c869710d63483c5fd01ec338f561e8ddb026a/evidence/chatgpt/xy-split-v2-097792eb/README.md).

    sha256sum -c evidence/chatgpt/xy-adopt-9c9c8697/SHA256SUMS
    node papers/verify.mjs
    python3 -B evidence/chatgpt/xy-split-v2-097792eb/verify.py "$CODE"
    DIR=$(mktemp -d)
    git archive 9c9c869710d63483c5fd01ec338f561e8ddb026a papers/X.1 papers/Y.1 papers/README.md papers/VERIFY.md evidence/chatgpt/xy-split-v2-097792eb | tar -xf - -C "$DIR"
    (cd "$DIR" && sha256sum -c evidence/chatgpt/xy-split-v2-097792eb/SHA256SUMS)

[Study inputs](../../../papers/X.1/Study/README.md) · [Reader and tests](../../../papers/X.1/Daily/README.md) · [Original review record](https://github.com/antaris82/CNNA-Research/blob/9c9c869710d63483c5fd01ec338f561e8ddb026a/evidence/chatgpt/xy-split-v2-097792eb/CHECKS.log)
