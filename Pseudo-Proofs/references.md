---
namespace: references
imports: []
---

# Sources

The entries identify the version and the hypotheses used in the proofs. A background citation explains a method or notation. Bounds particular to this proof, including counts of recursive calls, are derived in the corresponding modules. Unless a base is displayed, logarithms in these notes have base two.

<a id="references::ref::Luks"></a>`ref::Luks`

E. M. Luks, [Isomorphism of graphs of bounded valence can be tested in polynomial time](https://ix.cs.uoregon.edu/~luks/iso.pdf), *Journal of Computer and System Sciences* **25** (1982), 42–65. Sections 2.1 and 3.1 give the layer method, color automorphisms and the restriction on composition factors. The incidence flags and the bound on the number of filters are developed here.

---

<a id="references::ref::FHL"></a>`ref::FHL`

M. Furst, J. Hopcroft and E. Luks, [Polynomial-time algorithms for permutation groups](https://doi.org/10.1109/SFCS.1980.34), *FOCS* (1980), 36–41. For the stabilizer chain, membership and short programs see also Theorems 1 and 2 of the [Cornell report](https://hdl.handle.net/1813/6282). We include the construction of the relators used on our covers.

---

<a id="references::ref::KL"></a>`ref::KL`

W. M. Kantor and E. M. Luks, [Computing in quotient groups](https://pages.uoregon.edu/kantor/PAPERS/quotient.pdf), *STOC* (1990), 524–534. See the [list of problems](https://pages.uoregon.edu/kantor/PAPERS/quotient.pdf#page=4) on pp. 526–527. P10(iii) gives faithful representations of composition factors, P11(iii) gives a chief series, and P12 identifies the simple type. P13(i),(iii) construct a Sylow subgroup and normalize a Sylow subgroup of a normal subgroup in the ambient group.

For intersections under normalization P4(i) suffices. Our algorithm makes no direct call to P4(iii) or P7. For centralizers of normalized sections we use P6(i), restated by Luks and Miyazaki as Lem. 3.2. For linear kernels we use their Lem. 3.16. This avoids appealing to the deferred proofs of P9(ii)–(iii).

---

<a id="references::ref::Kantor"></a>`ref::Kantor`

W. M. Kantor, [Sylow's theorem in polynomial time](https://pages.uoregon.edu/kantor/PAPERS/ptimeSylow.pdf), *Journal of Computer and System Sciences* **30** (1985), 359–394. The [replacement theorem](https://pages.uoregon.edu/kantor/PAPERS/ptimeSylow.pdf#page=12), Thm. 9.1(ii), recovers the natural action for an alternating simple group of order strictly greater than the eighth power of the given faithful degree.

The theorem is restated there. For the construction see the same author's [Polynomial-time algorithms for finding elements of prime order and Sylow subgroups](https://pages.uoregon.edu/kantor/PAPERS/primeorder.pdf#page=8), *Journal of Algorithms* **6** (1985), 478–514, especially B1–B3 and Thm. 6.2.

---

<a id="references::ref::GK"></a>`ref::GK`

R. M. Guralnick and W. M. Kantor, [Probabilistic generation of finite simple groups](https://pages.uoregon.edu/kantor/PAPERS/gkfinal.pdf), *Journal of Algebra* **234** (2000), 743–792. Apply the [corollary on p. 745](https://pages.uoregon.edu/kantor/PAPERS/gkfinal.pdf#page=3) to a nonabelian simple group itself. Each nonidentity element belongs to a generating pair. Only existence is needed for the deterministic searches.

---

<a id="references::ref::LM"></a>`ref::LM`

E. M. Luks and T. Miyazaki, [Polynomial-time normalizers](https://dmtcs.episciences.org/articles/531), *Discrete Mathematics and Theoretical Computer Science* **13** (4) (2011), 61–96. [Lem. 3.2](https://dmtcs.episciences.org/articles/531/download#page=8) treats centralizers under normalization in permutation quotients. [Lem. 3.16](https://dmtcs.episciences.org/articles/531/download#page=14) finds the kernel of a linear representation of an arbitrary permutation group. See also Section 3.6 for representations of automorphism groups.

[Prop. 3.17, Problems 20 and 22](https://dmtcs.episciences.org/articles/531/download#page=15), returns all vector and subspace transports for a fixed group class. For a deterministic bound, charge the characteristic by value. We use this result on an explicit solvable permutation group, so the class parameter is two. The invariant-subspace reduction in Section 5 provides background for the auxiliary transport recursion.

---

<a id="references::ref::GMP"></a>`ref::GMP`

R. M. Guralnick, A. Maróti and L. Pyber, [Normalizers of primitive permutation groups](https://arxiv.org/abs/1603.00187), version 2. In the [abelian-factor bound](https://arxiv.org/pdf/1603.00187v2#page=15) (Cor. 6.7) choose a prime divisor of the degree of the primitive permutation group. This gives the bound on the product of the orders of the abelian composition factors.

---

<a id="references::ref::Babai"></a>`ref::Babai`

L. Babai, [Graph isomorphism in quasipolynomial time](https://arxiv.org/abs/1512.03547), *STOC* (2016). The references here are to the author's [revision 2.5](https://people.cs.uchicago.edu/~laci/quasi25.pdf#page=5), dated 2 November 2018. Thm. 1.1.1 gives quasipolynomial time for string isomorphism with a permutation group specified by generators. See Section 1.1.2 and [Section 11.1](https://people.cs.uchicago.edu/~laci/quasi25.pdf#page=79) for the coset formulation. The cubic logarithmic exponent used for the first two degree bounds comes from the analysis by Helfgott below.

---

<a id="references::ref::Helfgott"></a>`ref::Helfgott`

H. A. Helfgott, [Graph isomorphisms in quasi-polynomial time](https://arxiv.org/pdf/1710.04574#page=1), Séminaire Bourbaki, exposé 1125 (2017), English version with Appendix B and translation by J. Bajpai and D. Donà. Thm. 1.1 and the opening conventions specify the string problem and the coset output. The refined analysis in [Appendix A.2](https://arxiv.org/pdf/1710.04574#page=39), especially (13)–(14) and the conclusion on p. 42, gives the exponent $O(\log^3 n)$ for that version of the algorithm.

---

<a id="references::ref::GPVR"></a>`ref::GPVR`

S. P. Glasby, C. E. Praeger, K. Rosa and G. Verret, [Bounding the composition length of primitive permutation groups and completely reducible linear groups](https://arxiv.org/pdf/1712.05520v2#page=2), version 2. Thm. 1.3 bounds the composition length of a primitive group of degree $b\ge2$ by $(8\log b-4)/3$.

---

<a id="references::ref::Pyber"></a>`ref::Pyber`

L. Pyber, [On the orders of doubly transitive permutation groups, elementary estimates](https://doi.org/10.1016/0097-3165(93)90053-B), *Journal of Combinatorial Theory, Series A* **62** (1993), 361–366. For the stabilizer chain and Babai's splitting argument see H. A. Helfgott and Á. Seress, [On the diameter of permutation groups](https://arxiv.org/pdf/1109.3550v5#page=6), Section 1.5. These are background for the argument. We derive the numerical bounds on the base here.

---

<a id="references::ref::Maroti"></a>`ref::Maroti`

A. Maróti, [On the orders of primitive groups](https://users.renyi.hu/~maroti/primitive.pdf), *Journal of Algebra* **258** (2002), 631–640. See [Thm. 1.1](https://users.renyi.hu/~maroti/primitive.pdf#page=2) for the product actions, Mathieu exceptions and remaining order bound. The introduction records the Praeger–Saxl bound $4^b$ in degree $b$ for groups missing $A_b$. [Cor. 1.2](https://users.renyi.hu/~maroti/primitive.pdf#page=3) gives the stronger bound $3^b$ under the same hypothesis.

---

<a id="references::ref::GNW"></a>`ref::GNW`

D. Gross, S. Nezami and M. Walter, [Schur–Weyl duality for the Clifford group with applications](https://doi.org/10.1007/s00220-021-04118-7), *Communications in Mathematical Physics* **385** (2021), 1325–1393. Section 4.1 gives background on isotropic subspaces and commutants of complex Clifford tensor powers. The finite-field construction of a basis of lines in the fourth tensor power is proved here.

---

<a id="references::ref::GKKL"></a>`ref::GKKL`

R. M. Guralnick, W. M. Kantor, M. Kassabov and A. Lubotzky, [Presentations of finite simple groups: profinite and cohomological approaches](https://ems.press/content/serial-article-files/29485), *Groups, Geometry, and Dynamics* **1** (2007), 469–523. [Lem. 3.10](https://ems.press/content/serial-article-files/29485#page=9) treats cohomology of direct products with external tensor product coefficients. [Lem. 5.2](https://ems.press/content/serial-article-files/29485#page=15) treats a faithful irreducible module with nonzero positive-degree cohomology. We give a direct argument for degree one.

---

<a id="references::ref::BT"></a>`ref::BT`

H. Bradford and A. Thom, [Short laws for finite groups of Lie type](https://ems.press/content/serial-article-files/53103?nt=1), *Journal of the European Mathematical Society* **28** (2026), 4063–4103. [Thm. A.5](https://ems.press/content/serial-article-files/53103?nt=1#page=29) records the derived-length bound three for outer automorphism groups of finite simple groups of Lie type and alternating groups of degree at least five.

---

<a id="references::ref::Atlas"></a>`ref::Atlas`

J. H. Conway, R. T. Curtis, S. P. Norton, R. A. Parker and R. A. Wilson, *Atlas of Finite Groups*, Oxford University Press (1985). For the outer automorphism bound we use the online ATLAS entries for the [sporadic groups](https://brauer.maths.qmul.ac.uk/Atlas/v3/spor/) and the [Tits group](https://brauer.maths.qmul.ac.uk/Atlas/v3/exc/TF42/).

---

<a id="references::ref::SW"></a>`ref::SW`

P. Schweitzer and D. Wiebking, [A unifying method for the design of algorithms canonizing combinatorial objects](https://arxiv.org/pdf/1806.07466v2#page=5), *STOC* (2019). See Section 3 and [Section 7, Problem 14 and Lem. 15](https://arxiv.org/pdf/1806.07466v2#page=18) for labeling cosets and the intransitive and transitive cases of canonization. We prove the two-sided matching rules and their costs separately.

---

<a id="references::ref::KMT"></a>`ref::KMT`

A. Kleshchev, L. Morotti and P. H. Tiep, [Lower bounds for dimensions of irreducible representations of symmetric groups](https://doi.org/10.1090/proc/14873), *Proceedings of the American Mathematical Society* **148** (2020), 1439–1445. [Theorems B and C in version 3](https://arxiv.org/pdf/1903.09853v3#page=2) concern ordinary linear actions of the symmetric group in odd and even characteristic, respectively. The independent check using Specht modules applies them only after linearization and induction.

---

<a id="references::ref::Law"></a>`ref::Law`

S. Law, [Representation Theory of Symmetric Groups](https://math.berkeley.edu/~ltomczak/notes/Mich2022/RepSn_Notes.pdf#page=8), Cambridge Part III lectures, notes by L. Tomczak, 2022. Sections 2.1 and 2.2 explain the tabloid form and Specht modules. The remarks on pp. 16–17 describe the modular classification. We include its proof in the form used for the dimension estimates.

---

<a id="references::ref::HLM"></a>`ref::HLM`

Z. Halasi, M. W. Liebeck and A. Maróti, [Base sizes of primitive groups: bounds with explicit constants](https://doi.org/10.1016/j.jalgebra.2018.10.043), *Journal of Algebra* **521** (2019), 16–43. [Cor. 1.3 in the preprint](https://arxiv.org/pdf/1802.06972v1#page=2) gives a base of size at most $\max(\sqrt n,25)$ for a primitive group of degree $n$ missing $A_n$. Only existence of the base is used. We also use [Prop. 5.9](https://arxiv.org/pdf/1802.06972v1#page=16) for the strong-base alternative and the [field reduction in the proof of Thm. 5.4](https://arxiv.org/pdf/1802.06972v1#page=17).

---

<a id="references::ref::BLS"></a>`ref::BLS`

T. C. Burness, M. W. Liebeck and A. Shalev, [Generation and random generation from simple groups to maximal subgroups](https://doi.org/10.1016/j.aim.2013.07.009), 2013. [Thm. 1](https://www.ma.imperial.ac.uk/~mwl/maxgenfinal.pdf#page=2) gives four generators for every maximal subgroup of a finite simple group.

---

<a id="references::ref::BEJ"></a>`ref::BEJ`

A. Ballester-Bolinches, R. Esteban-Romero and P. Jiménez-Seral, [Maximal subgroups of small index of finite almost simple groups](https://arxiv.org/abs/2203.16976). [Theorem A(4)](https://arxiv.org/pdf/2203.16976#page=4) bounds the order of the outer automorphism group of a nonabelian simple group by three times the binary logarithm of its least proper subgroup index. The restrictions in part (5) concern a sharper bound.

---

<a id="references::ref::Guo"></a>`ref::Guo`

Z. Guo, [$\mathcal P$-schemes and deterministic polynomial factoring over finite fields](https://arxiv.org/abs/1706.10028). [Thm. 8.1](https://arxiv.org/pdf/1706.10028#page=207) recalls the classification of finite simple groups. Only the list of families is used.

---

<a id="references::ref::DKST"></a>`ref::DKST`

B. Das, A. Kumar, S. Sharma and D. Thakkar, [Linear space data structures for finite groups with constant query-time](https://arxiv.org/abs/2303.01957). [Thm. 7(iii) in the preprint](https://arxiv.org/pdf/2303.01957#page=11) specifies the classical families. We use the odd orthogonal representative in odd characteristic, with the symplectic series covering the corresponding even characteristic groups.

---

<a id="references::ref::Harrigan"></a>`ref::Harrigan`

K. Harrigan, [Aschbacher's theorem for the general linear group](https://arxiv.org/abs/2112.02430). [Lem. 0.1.13](https://arxiv.org/pdf/2112.02430#page=9) and [Definitions 0.2.7–0.2.8](https://arxiv.org/pdf/2112.02430#page=12) give the form types, isometry groups and their projective versions.

---

<a id="references::ref::GPS"></a>`ref::GPS`

N. Gill, L. Pyber and E. Szabó, [A generalization of a theorem of Rodgers and Saxl for simple groups of bounded rank](https://arxiv.org/abs/1901.09255). [Prop. 2.3](https://arxiv.org/pdf/1901.09255#page=2) bounds the order of a finite simple group of Lie type of rank $s$ by the $8s^2$ power of its least nontrivial complex representation degree.

---

<a id="references::ref::HJ"></a>`ref::HJ`

M. Hajiaghayi and M. JafariRaviz, [Deterministic $n^{O(\log n)}$ graph isomorphism algorithm via inherited decompositions](https://arxiv.org/abs/2611.01399v2), preprint, version 2 (2026). We use [Prop. 7.2](https://arxiv.org/pdf/2611.01399v2#page=24) for arbitrary permutation groups by generators, including the subgroup in the answer and the polynomial in the description length. The bounded-degree result [Thm. 1.1](https://arxiv.org/pdf/2611.01399v2#page=2) is used only for comparison. For the earlier construction of the quotient by common translations see the [proof of Thm. A.20, pp. 66–68](https://arxiv.org/pdf/2611.01399v2#page=67). The theorem there concerns solvable implicit multicoset transport.

---

<a id="references::ref::ADS"></a>`ref::ADS`

S. Arunachalam, A. Dutt and L. Schatzki, [Graph Isomorphism in Parameterized Quantum Polynomial Time](https://arxiv.org/abs/2612.37693v1), preprint, version 1 (22 December 2026). Their bounded-error quantum algorithm achieves quasipolynomial dependence on the maximum degree and polynomial dependence on graph order. We adapt the following parts of their proof to right actions and deterministic classical computation.

- [Def. 5.2 and Lem. 5.3](https://arxiv.org/pdf/2612.37693v1#page=26) and [Sects. 5.2–5.3](https://arxiv.org/pdf/2612.37693v1#page=31) reduce the task to finding one restriction and organize the comparison by lists of transporters.
- [Sect. 5.4 and Lem. 5.11](https://arxiv.org/pdf/2612.37693v1#page=35) give the affine compatibility test and the projections onto fixed spaces. The authors credit Hajiaghayi and JafariRaviz for the affine construction.
- [Sect. 5.5, Lems. 5.14–5.15 and Eqs. (11)–(13)](https://arxiv.org/pdf/2612.37693v1#page=39) select maximal conjugation images, describe diagonal constraints and extend a map from one root in each connected component.

We give the classical implementations and their costs below the individual statements. No quantum subroutine or bound on its cost is assumed.

---

<a id="references::ref::AB"></a>`ref::AB`

S. H. Alavi and T. C. Burness, [Large subgroups of simple groups](https://arxiv.org/abs/1311.6733v2). We use the classical order estimates in Lem. 4.2 and Cor. 4.3, the geometric types of [Sect. 4.2](https://arxiv.org/pdf/1311.6733v2#page=8), the lists in Props. 4.7, 4.17, 4.22 and 4.23 and the exclusion in [Cor. 4.31](https://arxiv.org/pdf/1311.6733v2#page=20). The application of the lists is only in natural dimension at least 32. The construction of a chain inside an arbitrary subgroup is given here.

---

<a id="references::ref::BS"></a>`ref::BS`

T. C. Burness and Á. Seress, [On Pyber's base size conjecture](https://arxiv.org/abs/1309.5584v2), [Thm. 2.5](https://arxiv.org/pdf/1309.5584v2#page=5). For a primitive permutation group of degree $n$ other than $A_n,S_n$, four distinguished colors suffice to leave just the identity.

---

<a id="references::ref::DHM"></a>`ref::DHM`

H. Duyan, Z. Halasi and A. Maróti, [A proof of Pyber's base size conjecture](https://arxiv.org/abs/1611.09487v2). For the convention on natural projective classical actions see [Sect. 3.3](https://arxiv.org/pdf/1611.09487v2#page=17) and the discussion preceding Thm. 3.17. We use the explicit tensor statement of Halasi, Liebeck and Maróti.

---

<a id="references::ref::NS"></a>`ref::NS`

N. Nikolov and D. Segal, [On finitely generated profinite groups, II. Products in quasisimple groups](https://arxiv.org/abs/math/0604400v1). For the order of the Schur multiplier of a simple group of Lie type and the quotient description of its perfect central covers see the [end of Sect. 2](https://arxiv.org/pdf/math/0604400v1#page=8). We use the bound by 48 outside the two linear series, and the rank-plus-one bound in those series away from finitely many exceptions.

---

<a id="references::ref::Collins"></a>`ref::Collins`

M. J. Collins, [Modular analogues of Jordan's theorem for finite linear groups](https://arxiv.org/abs/0709.3245), [Thm. A](https://arxiv.org/pdf/0709.3245#page=2). For a finite linear group in characteristic $p$ in dimension $a\ge71$, after dividing by the normal $p$-core there is an abelian normal subgroup whose product with the components of Lie type in characteristic $p$ has index at most $(a+2)!$. We apply the result over the algebraic closure and use the trivial order bound below that dimension.

---

<a id="references::ref::Nguyen"></a>`ref::Nguyen`

H. N. Nguyen, [Quasisimple classical groups and their complex group algebras](https://arxiv.org/abs/1108.2896v1). The [proof of Lem. 2.4](https://arxiv.org/pdf/1108.2896v1#page=3) records the exceptional multipliers and the simply connected covers away from them. For the ordinary special linear, special unitary and symplectic covers see also the proofs of Lems. 3.2, 4.1 and 5.1. We use these group identifications only in natural dimension at least 16.

---

<a id="references::ref::GLT"></a>`ref::GLT`

R. M. Guralnick, M. Larsen and P. H. Tiep, [Character levels and character bounds. II](https://arxiv.org/abs/1904.08070v2), [proofs of Thms. 3.5–3.6](https://arxiv.org/pdf/1904.08070v2#page=8). Background for the parabolic and character-orbit arguments. The embeddings used for the modular representations are proved here.
