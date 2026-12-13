# Theorem 1 and the four comparison targets

[Preprint and supplement](https://doi.org/10.5281/zenodo.25133198). The full proof map in the supplement includes the reference implementation and numerical checks. Paths here refer to the modular Lean 4.36.0 project.

## Theorem 1 and Table 2 (Sections 1 and 5)

| Target in Burnside | Order theorem | Isomorphism theorem | Cumulative right endpoints of the blocks of equal moduli, starting at modulus 1 |
|---|---|---|---|
| result16 | Cert.order_16 | Cert.commutator_structure | 106, 135, 185, 232, 256 |
| result25 | C25.order_25 | C25.commutator_structure | 241, 487, 625 |
| result27 | C27.order_27 | C27.commutator_structure | 254, 436, 615, 729 |
| result32 | C32.order_32 | C32.commutator_structure | 334, 484, 580, 776, 939, 1024 |

The first left endpoint is zero. Successive differences give, respectively, the multiplicities

* 106, 29, 50, 47, 24 at 1, 2, 4, 8, 16
* 241, 246, 138 at 1, 5, 25
* 254, 182, 179, 114 at 1, 3, 9, 27
* 334, 150, 96, 196, 163, 85 at 1, 2, 4, 8, 16, 32.

Theorem 1 suppresses only singleton factors. The sums of the valuations are 366, 522, 882 and 2007. For a valuation sum s at the prime p, the order of the derived subgroup is p^s. Multiplying that order by n² gives 2^374, 5^526, 3^888 and 2^2017. Lean proves the products by evaluating `count` via `count_eq` and `derived_order`. It proves the actual isomorphisms to dependent products. Regrouping the consecutive equal moduli and suppressing trivial factors are mathematical notation in print. There is no separate Lean theorem with nested binary products.

## Origin of the identification proof

**General recurrence.** Will Chen posed [MathOverflow question 485088](https://mathoverflow.net/questions/485088). The comment in [Factors.lean](Factors.lean#L5) refers to Aldo Roberto Pessolano's earlier Lean solution under the account PianothShaveck. The [signed Left to Solve submission](https://lefttosolve.com/api/submissions/2abb2493d9a6d6731a058444) of 12 December 2026 records GPT-6.3 Astra as the model and identifies the two original files by content.

| Receipt | Original file | Git blob |
|---|---|---|
| 87158 | `proofs/mo-485088.lean` | `bc6b6c898977e641e0ac92f5cb0fae1aa64f7d10` |
| 87159 | `statements/mo-485088.lean` | `97cc32b3fc64b25f39024fed1fb04fbecde46d4a` |

The statement defines the walks and relations. The proof of `OMA.solution` gives finiteness, existence of a normalized section and an order recurrence from the preceding marked quotient. It supplies no numerical certificates. In the proof file, `exactIndex` (lines 341–355) identifies the subgroup of relations with the kernel of the surjective Schreier labeling. It takes cardinalities of the resulting quotient equivalence.

**First complete case, exponent 16.** The standalone Lean 4.33.1 development combined those definitions and the proof in `General.lean`. Selected private lemmas from that file were copied into the `FactorBridge` namespace. The original proof's lines 12–21, 57–340 and 343–351 occur verbatim in the 4.33.1 `Factors.lean`. They include the path calculus, compression of power relations, the labeling and its kernel argument. In place of the cardinality step, [FactorBridge.iso](Factors.lean#L301-L313) retains the additive equivalence between the edge quotient and the abelianization of the normal subgroup K. Compare [exactIndex](General.lean#L408-L422) in the port.

The rank-two torus reduction and the matrix checks supply the numerical input. [Cert.order_16](Order.lean#L141) computes the order. [Cert.factors16](Factors.lean#L334) combines the equivalence with the bijective map from the certified cyclic product. [Cert.derived_bridge and Cert.commutator_structure](Result.lean) identify the resulting group with the commutator subgroup of the metabelian quotient.

**Extensions and port.** The [Zenodo supplement](https://doi.org/10.5281/zenodo.25133198) preserves the initial 4.33.1 files `lean/General.lean`, `lean/Order.lean`, `lean/Factors.lean` and `lean/Result.lean` byte for byte. Its `spec.py` specializes the order and product arguments for [25](Result25.lean), [27](Result27.lean) and [32](Result32.lean). Each case has its own packed data and kernel checks. All three use `FactorBridge.iso` and `Cert.derived_bridge` directly.

The same supplement contains the modular 4.36.0 port under `port436/`. This repository's [initial commit](https://github.com/PianothShaveck/MetabelianBurnsideOrders/tree/4f17cf2de40a43f5a0c61960f8259e364013ccb1) contains that port's proof sources. The port exposes the formerly private lemmas, updates Mathlib names and retains the order step as [OMA.stepOrder](General.lean#L430-L435). It omits the separate general finiteness induction and section-existence argument. [Binary.metabelian](Torus.lean#L102-L105) supplies an explicit section for the step used in all four cases.

## Structural steps

The LaTeX labels are stable even if section or equation numbering changes. In the first rows, unqualified names belong to OMA.S_mo_485088. 

| Manuscript step | File and declarations | Role |
|---|---|---|
| Free and metabelian quotients | [General](General.lean), Words, powers, B, H, proj. [Solution](Solution.lean), Burnside.Free and Meta | Normal closure of all powers and second derived quotient, with two free generators indexed by Fin 2. |
| Marked torus | [Torus](Torus.lean), Binary.coord, back, xy_pos, recover, grid, card_A, secW, sec_one, sec_proj | Exponent sums, inverse by multiplication, agreement on generators, section with canonical integer representatives. |
| (2.1), index | General, mulOrder, exactIndex, OMA.stepOrder. Torus, Binary.metabelian. [Result](Result.lean), Cert.derived_bridge | Index product and induced map with image the commutator subgroup and kernel the second derived subgroup. The general recurrence is used at rank two and derived level one. |
| (2.2)–(2.4), cocycle, power, relations | General, Walk, Edges, trace, loop, rows, C, cmul, cgen, cpow, cloop, extend | Composition of walks, evaluation on a generator and power, and extension from positive generators by the concatenation rule. The exported adapters are charge and the ch_ declarations. |
| Lemma 2 (compression) | General, test and ch_test | The paper’s J corresponds to the local L in Lean. Subtract the section cost after each edge. In the reverse direction compare a loop followed by the section word with the section word alone. |
| Proposition 3 (bridge) | General, sch, label, telescope, vanishes, ontoLabel, factor, exactIndex. [Factors](Factors.lean), FactorBridge.iso in OMA.S_mo_485088 | The row subgroup equals the kernel of the Schreier labeling by universal factorization through the abelianization. Factors retains the equivalence itself from the same argument. |
| Lemma 4 (path independence) | [Flat](Flat.lean), Binary.via_x | The paper's Φ is the local R in Lean. The only hypotheses on the labeling are Vertical, Wrap and Flat for the given g. The last horizontal edge uses cmod. The cocycle defect is zero on generators and therefore zero everywhere. The conclusion evaluates the sum along the horizontal prefix with canonical first coordinate. |
| Proposition 5, (3.1)–(3.2), necessity | [Flat](Flat.lean), Binary.cmod, Norm, nm, np, gauge, norm_y, necessary | Pure circuits extend the section calculation. The words ending in the common suffix give the vertical difference. |
| Proposition 5, sufficiency | Flat, via_x and reduced | The aggregate cost for any word equals the one for the section word with its displacement. Together with the bottom and vertical conditions this gives both requirements of ch_test. |
| Torsion and horizontal sums | [Compression](Compression.lean), Binary.torsion_cost, line, strip, strip_eq | Direction 1 gives n-torsion using the bottom relation. In the numeric encoding 0 denotes the identity and 1 denotes X. |
| Lemma 6(1), starts | Compression, Binary.orbit. Points files, starts | Translate by a power of the direction to height below its vertical component. For vertical component zero all starts are retained. |
| Lemma 6(2), single origin | [SingleStart](SingleStart.lean), Binary.singleStart | Compare the two orders of concatenating section words, then cancel using orbit. Used at 25, 27, 32. The 16 proof checks all horizontal starts and uses the vertical shift argument at the end of Semantics.lowerRows. |
| Lemma 6(3), unit powers | Compression, Binary.reindex and transfer | Permute all n summands, use via_x on the two words of the same displacement, then np. |
| Proposition 7 (criterion) | [Criterion](Criterion.lean), GeneralCert.Witness, genuine, killed, ann, dualOK, phi_basis, every, encode, exactOrder | Abstract order argument. The general statement uses bottom, difference and strip rows, obtaining the circuit from stripX for n>1. The concrete versions also check the circuit explicitly. |
| Isomorphism in Proposition 7 | Order and Result files below, plus Factors for 16 | The general order lemma is not a general isomorphism theorem. The paper presents the common argument of the four concrete isomorphism proofs. |

The introduction's finiteness argument is standard background. The formal numerical proofs compute a positive cardinality directly. The module presentation following Proposition 5 restates the universal property in Binary.reduced. Applying it to the quotient labeling and to the named generators explains the two inverse maps on paper. No extra abstract module-isomorphism declaration is used in the verification.

## Section 4, Proposition 7 and (4.1)

The column a consists of the horizontal generators. Its transform b is basis in the concrete Order files. The map Ψ is isoMap in [Factors](Factors.lean) for 16 and in [Result25](Result25.lean), [Result27](Result27.lean) and [Result32](Result32.lean) otherwise. Its value is total on the least nonnegative representatives. The proof of map_add' uses ann to reduce each sum modulo dᵢ. The equations a=Vb and Db=0 are span and ann. The additive generation argument every and the passage to bounded digits in onto prove surjectivity. The proof of injectivity computes the coordinates of φ∘Ψ via phi_basis and readOff. The same bound 0 ≤ zᵢ(n/dᵢ) < n gives oneToOne. Thus the product map in the paper uses exactly the digit representatives from encode. The final factors proofs pass from these representatives to ZMod via their canonical values.

The two generators make16.py and make.cpp are supplied with the preprint. Divisibility at each elimination level refers to the current residual row. In make.cpp, work and upto retain the result of earlier reductions. The recording pass and make16.py replay the reductions in pivot order. The triangular elimination, back substitution and recipe for F are outside Lean. Lean checks the resulting equations and the entire dual test. In particular it does not need to deduce WF from the program that constructs F.

## Section 5, Table 1 and Appendix A

For a horizontal table H, N_g^H, Δ_g^H and P_g^H correspond to along, square and across. The input before reduction in square is the first line plus n−1 copies of the second. The notation L_g(t,w) denotes Binary.Norm on general words. The bounds on actual dot-product quotients in Appendix A describe the data. The proof uses field bounds and a checked equality, without assuming accuracy of integer reciprocal multiplication.

Use suffixes 25, 27, 32 on the module names below for the larger computations. For 16 there is no suffix except on Data16. The concrete namespaces are Cert, C25, C27 and C32. The numeric proofs implement the order criterion directly. They do not assume a Witness or invoke an unproved assertion about its existence.

| Check in the manuscript | Source layer and exact declarations |
|---|---|
| Data and finite verification | Digits, xyI, go, along, square, across, row, dd. Data16 or the WW, VV, FF, PP, RR files. The tables ww, vv, ff, pp, rr denote W, V, F, U, R₀. The remaining fields are code, gen, whichG, multG. |
| Appendix A, Lemma 8 (carry) | Pack.noCarry and Value.combine, collect, scale, with the namespace chosen as above. The step Sᵢ=Tᵢ+bSᵢ₊₁ appears as step and the induction as aux. |
| Reduction modulo n | At 16, Pack.dmod, lane_low and Value.val_low. Otherwise Pack.band, mask_ok, simple, compact, quo_ok, digit and Value.val_low. Digits.low checks the candidate integer equality and falls back to the input. No reciprocal approximation theorem is presumed. |
| Matrix arithmetic | Value.val_unit, val_lin, mix_val. Rows.go_lt, dd_props, u_legal, showLine, showSquare, showStrip. A square uses the coefficient n−1 for subtraction on groups killed by n. |
| VW=I | chkW_ok, Order.span |
| UR₀=DW | chkP_ok, Order.ann. Authenticity follows from chkR_ok and Semantics.upperRow, using gauge and necessary. The strip code checks parity after subtracting n. For even 16 the original test uses the equivalent parity of c. |
| WF=diag(n/dᵢ) | chkF_ok, Order.phi_basis |
| Point indexing and coverage | Points.pt_ix, ix_pt, point_move, gen_bound, cover, starts. chkG_ok checks a unit exponent and direction index for every point. |
| Dual labels | Semantics.ff_ok, ww_ok, rr_ok, readLine, readStrip, checkSquare, lowerRows. chkTree_ok checks the bottom. chkBase_ok checks packed bounds and circuits. chkL_ok and, for larger n, allS check the strip and vertical relations. |
| Digit representatives and order | Order.ka, ra, ann, span, representsDual, dualOK, phi, phi_basis, every, onto, readOff, oneToOne, derived_order, order_n (with n replaced by the exponent). |
| Addition and bijectivity | Factors.isoMap and factors16 in Cert, or isoMap and factors25, factors27, factors32 in the respective Result files. Cert.derived_bridge is reused in all four instances of commutator_structure. |

For 16 the checks are in [Tests](Tests.lean) and [TestsL](TestsL.lean). Otherwise Defs supplies the Boolean tests and eager_eq, the Bx files prove each finite block by kernel reduction and All combines the intervals with spanCheck, joint and the direction case split. The sequence is in modules.txt. The number of tests in the paper is a description of the ranges. The logical assertions are pointwise, including coverage, and do not rely on the printed totals.


## Comparator

[Challenge](Challenge.lean) and [Solution](Solution.lean) state identical targets in separate modules. The comparison configuration names all four. The proof module imports no challenge or external witness generator. The term Subgroup.derivedSeries (Free n) 2 gives the second derived subgroup. The order calculation uses OMA.stepOrder as described above.
