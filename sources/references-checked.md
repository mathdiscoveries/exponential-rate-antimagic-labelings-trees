# Place for McDiarmid's inequality

| Key | Work consulted | URL / DOI | Read depth | Use |
|---|---|---|---|---|
| `Warnke` | L. Warnke, *On the method of typical bounded differences*, Combin. Probab. Comput. **25** (2016), 269–299. Read in arXiv:1212.5796v1. | https://arxiv.org/abs/1212.5796 | full text, relevant sections | Theorem 1 (p. 2) states McDiarmid's inequality for independent random variables, for deviations above the mean, and credits C. McDiarmid, *On the method of bounded differences* (1989). That survey was not read. |

`proof.md` states the inequality in Section 0 for both sides, with a weaker constant in the exponent, and uses it in
Lemmas 5.1 and 5.2. `exists_tail` in `PathsAsymptoticallyMinimizeNumberAntimagicLabelings/ProdExp.lean` proves the form
that the Lean proof needs.

```json
{"standard": "cited-places v1", "places": [
  {"key": "Warnke", "place": "Theorem 1", "opened": "https://arxiv.org/abs/1212.5796v1", "edition": "arXiv:1212.5796v1", "words": "Theorem 1 (‘Bounded differences inequality’). [28] Let X = (X1 , . . . , XN ) be a family of independent random variables with Xk taking values in a set Λk ."}
]}
```
