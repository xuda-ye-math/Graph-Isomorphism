---
namespace: references
imports: []
---

# Sources

The entries identify the version and the hypotheses used in the proofs. A background citation explains a method or notation. Bounds particular to this manuscript, including counts of recursive calls, are derived in the corresponding modules. Unless a base is displayed, logarithms in these notes have base two.

<a id="references::ref::Luks"></a>`ref::Luks`

E. M. Luks, [Isomorphism of graphs of bounded valence can be tested in polynomial time](https://ix.cs.uoregon.edu/~luks/iso.pdf), *Journal of Computer and System Sciences* **25** (1982), 42–65. Sections 2.1 and 3.1 give the layer method, color automorphisms and the restriction on composition factors. The incidence flags and the bound on the number of filters are developed here.

---

<a id="references::ref::FHL"></a>`ref::FHL`

M. Furst, J. Hopcroft and E. Luks, [Polynomial-time algorithms for permutation groups](https://doi.org/10.1109/SFCS.1980.34), *FOCS* (1980), 36–41. For the stabilizer chain, membership and short programs see also Theorems 1 and 2 of the [Cornell report](https://hdl.handle.net/1813/6282). We include the construction of the relators used on our covers.

---

<a id="references::ref::KL"></a>`ref::KL`

W. M. Kantor and E. M. Luks, [Computing in quotient groups](https://pages.uoregon.edu/kantor/PAPERS/quotient.pdf), *STOC* (1990), 524–534. See the [list of problems](https://pages.uoregon.edu/kantor/PAPERS/quotient.pdf#page=4) on pp. 526–527. P10(iii) gives faithful representations of composition factors, P11(iii) gives a chief series, and P12 identifies the simple type. P13(i),(iii) construct a Sylow subgroup and normalize a Sylow subgroup of a normal subgroup in the ambient group.

For intersections under normalization P4(i) suffices. The proof uses neither P4(iii) nor P7. For centralizers of normalized sections we use P6(i), restated by Luks and Miyazaki as Lem. 3.2. For linear kernels we use their Lem. 3.16. This avoids appealing to the deferred proofs of P9(ii)–(iii).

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

[Prop. 3.17, Problems 20 and 22](https://dmtcs.episciences.org/articles/531/download#page=15), returns all vector and subspace transports for a fixed group class. For a deterministic bound, charge the characteristic by value. We use this result on an explicit solvable permutation group, so the class parameter is two. The invariant-subspace reduction in Section 5 provides background for a separate recursion in this manuscript.

---

<a id="references::ref::GMP"></a>`ref::GMP`

R. M. Guralnick, A. Maróti and L. Pyber, [Normalizers of primitive permutation groups](https://arxiv.org/abs/1603.00187), version 2. Use the [subdirect product lemma](https://arxiv.org/pdf/1603.00187v2#page=7) (Lem. 2.2), the [abelian-factor bound](https://arxiv.org/pdf/1603.00187v2#page=15) (Cor. 6.7), and the [index bound for an irreducible normal subgroup](https://arxiv.org/pdf/1603.00187v2#page=27) (Thm. 10.4).

For the corollary choose a prime divisor of the permutation degree. In the theorem the normal subgroup must act irreducibly over the indicated field, and the vector space must have more than $3^{16}$ elements. Smaller spaces are treated separately.

---

<a id="references::ref::Babai"></a>`ref::Babai`

L. Babai, [Graph isomorphism in quasipolynomial time](https://arxiv.org/abs/1512.03547), *STOC* (2016). The references here are to the author's [revision 2.5](https://people.cs.uchicago.edu/~laci/quasi25.pdf#page=5), dated 2 November 2018. Thm. 1.1.1 gives quasipolynomial time for string isomorphism with a permutation group specified by generators. See Section 1.1.2 and [Section 11.1](https://people.cs.uchicago.edu/~laci/quasi25.pdf#page=79) for the coset formulation. This theorem alone suffices for the asymptotic graph bound.

---

<a id="references::ref::Helfgott"></a>`ref::Helfgott`

H. A. Helfgott, [Graph isomorphisms in quasi-polynomial time](https://arxiv.org/pdf/1710.04574#page=1), Séminaire Bourbaki, exposé 1125 (2017), English version with Appendix B and translation by J. Bajpai and D. Donà. Thm. 1.1 and the opening conventions specify the string problem and the coset output. The refined analysis in [Appendix A.2](https://arxiv.org/pdf/1710.04574#page=40), especially (13)–(14) and the conclusion on p. 42, gives the exponent $O(\log^3 n)$ for that version of the algorithm.

---

<a id="references::ref::GPVR"></a>`ref::GPVR`

S. P. Glasby, C. E. Praeger, K. Rosa and G. Verret, [Bounding the composition length of primitive permutation groups and completely reducible linear groups](https://arxiv.org/pdf/1712.05520v2#page=2), version 2. Thm. 1.3 bounds the composition length of a primitive group of degree $b\ge2$ by $(8\log_2 b-4)/3$.

---

<a id="references::ref::Pyber"></a>`ref::Pyber`

L. Pyber, [On the orders of doubly transitive permutation groups, elementary estimates](https://doi.org/10.1016/0097-3165(93)90053-B), *Journal of Combinatorial Theory, Series A* **62** (1993), 361–366. For the stabilizer chain and Babai's splitting argument see H. A. Helfgott and Á. Seress, [On the diameter of permutation groups](https://arxiv.org/pdf/1109.3550v5#page=6), Section 1.5. These are background for the argument. We derive the numerical bounds on the base here.

---

<a id="references::ref::Maroti"></a>`ref::Maroti`

A. Maróti, [On the orders of primitive groups](https://users.renyi.hu/~maroti/primitive.pdf), *Journal of Algebra* **258** (2002), 631–640. See Thm. 1.1 for the product actions, Mathieu exceptions and remaining order bound. The introduction records the Praeger–Saxl bound $4^b$ in degree $b$ for groups missing $A_b$. [Cor. 1.2](https://users.renyi.hu/~maroti/primitive.pdf#page=3) gives the stronger bound $3^b$ under the same hypothesis.

---

<a id="references::ref::GNW"></a>`ref::GNW`

D. Gross, S. Nezami and M. Walter, [Schur–Weyl duality for the Clifford group with applications](https://doi.org/10.1007/s00220-021-04118-7), *Communications in Mathematical Physics* **385** (2021), 1325–1393. Section 4.1 gives background on isotropic subspaces and commutants of complex Clifford tensor powers. The finite-field construction of a basis of lines in the fourth tensor power is proved here.

---

<a id="references::ref::GKKL"></a>`ref::GKKL`

R. M. Guralnick, W. M. Kantor, M. Kassabov and A. Lubotzky, [Presentations of finite simple groups: profinite and cohomological approaches](https://ems.press/content/serial-article-files/29485), *Groups, Geometry, and Dynamics* **1** (2007), 469–523. [Lem. 3.10](https://ems.press/content/serial-article-files/29485#page=9) treats cohomology of direct products with external tensor product coefficients. [Lem. 5.2](https://ems.press/content/serial-article-files/29485#page=15) treats a faithful irreducible module with nonzero positive-degree cohomology. We give a direct argument for degree one.

---

<a id="references::ref::Grizzard"></a>`ref::Grizzard`

R. Grizzard, [Minimal degrees of finite simple groups of Lie type](https://sites.lafayette.edu/grizzarr/files/2017/10/table.pdf#page=2). We use only Table 1b for the exceptional families in its parameter ranges, and only coarse bounds on order and permutation degree. For the isolated groups we use the online Atlas below. In particular the order of the Tits group is taken from the Atlas, since the final prime in Table 2 is misprinted.

---

<a id="references::ref::BT"></a>`ref::BT`

H. Bradford and A. Thom, [Short laws for finite groups of Lie type](https://ems.press/content/serial-article-files/53103?nt=1), *Journal of the European Mathematical Society* **28** (2026), 4063–4103. Appendix A.1.1, Thm. A.1, records low-dimensional isomorphisms. [Thm. A.5](https://ems.press/content/serial-article-files/53103?nt=1#page=29) records the derived-length bound three for outer automorphism groups of finite simple groups of Lie type and alternating groups of degree at least five.

---

<a id="references::ref::Atlas"></a>`ref::Atlas`

J. H. Conway, R. T. Curtis, S. P. Norton, R. A. Parker and R. A. Wilson, *Atlas of Finite Groups*, Oxford University Press (1985). For the order and outer group data we use the online ATLAS entries for the [sporadic groups](https://brauer.maths.qmul.ac.uk/Atlas/v3/spor/), including the [Monster](https://brauer.maths.qmul.ac.uk/Atlas/v3/spor/M/), [$G_2(3)$](https://brauer.maths.qmul.ac.uk/Atlas/v3/exc/G23/), [$G_2(4)$](https://brauer.maths.qmul.ac.uk/Atlas/v3/exc/G24/) and the [Tits group](https://brauer.maths.qmul.ac.uk/Atlas/v3/exc/TF42/).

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

Z. Halasi, M. W. Liebeck and A. Maróti, [Base sizes of primitive groups: bounds with explicit constants](https://doi.org/10.1016/j.jalgebra.2018.10.043), *Journal of Algebra* **521** (2019), 16–43. [Cor. 1.3 in the preprint](https://arxiv.org/pdf/1802.06972v1#page=2) gives a base of size at most $\max(\sqrt n,25)$ for a primitive group of degree $n$ missing $A_n$. Only existence is used.
