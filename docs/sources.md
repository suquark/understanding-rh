# Sources and attribution

The paper develops the case of the Riemann zeta function from the arithmetic tensor argument in [OpenAI's preprints and Lean project](https://github.com/openai/math). Its closing sections give the mathematical references and specify the role of OpenAI Codex. The [notices](../NOTICE) record the upstream revision and the [Apache 2.0 license](../LICENSE-OpenAI) for the upstream material.

The source snapshot is self-contained apart from the listed libraries. Earlier work used the local development snapshot stage2-peer-review-14 at `f97355ab2362de0e1f9a025eec9a014a026a0119`. The [change ledger](../inventory/changes.tsv) records SHA-256 digests of the Lean modules in this release relative to the earlier development snapshot `f3e87999d5ca3871f39997339b155c93c1e2f51c`. The latter is a reference for the ledger, outside this release history. The `trial` column identifies the file in this distribution. An empty cell means the file is absent from that snapshot. The comparison is by path. A move appears as a removal and an addition. The earlier paths in the ledger are historical references.

All project modules needed for verification are supplied here. The versioned libraries are listed in [the manifest](../lake-manifest.json).

## Reading the source ledger

Each Lean module under [RH/](../RH/README.md) has one row in [sources.tsv](../inventory/sources.tsv). The `stage2` path and `stage2_sha256` identify the distributed file. The physical line count includes comments and empty lines. The `stage1` fields record its main predecessor when one was recorded. The `cache` fields refer to the historical comparison against upstream source files. Those earlier trees are unnecessary for compilation.

The [cross-file credits](../inventory/source-credits.tsv) include ports, API patterns and uses of other files. For example [Batcher.lean](../RH/Tensor/Identities/Batcher.lean) identifies a port from the RAM sorting development. [FusionBox.lean](../RH/Tensor/Identities/FusionBox.lean) records the contribution of an earlier summation argument even though the files have different paths.

A matching digest establishes equality of file contents. A changed file may retain many of its predecessor's arguments. Only the file contents are compared. The paths, namespaces and line counts do not establish authorship.

The verification scripts, guides, examples and paper have separate roles from the mathematical modules. The [verification guide](verification.md) explains which parts of this distribution are checked on each run.

## File notices

The [upstream revision](https://github.com/openai/math/tree/0a7d702ba75db81ba09de7600adeefcd637588c1) uses [Apache-2.0](../LICENSE-OpenAI). The project uses [the same license for the formalization and verification software](../LICENSE). See the [scope of the license](../README.md#license-and-attribution).

The source ledger contains 450 files that differ from identifiable counterparts in the upstream archive. They carry a modification notice. Ten byte-identical files are preserved unchanged. A further 62 entries have earlier paths under `src/OAI/` but no direct matching file in that archive. Of these, 60 changed relative to the recorded local predecessor and also carry a modification notice. The notice describes an edit. It does not assign authorship on the basis of a namespace. The remaining two have been preserved unchanged relative to that local predecessor. The ledger and the [cross-file credits](../inventory/source-credits.tsv) give the available evidence for each comparison.
