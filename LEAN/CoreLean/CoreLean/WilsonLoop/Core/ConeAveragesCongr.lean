module

public import CoreLean.LocalLevels
public import CoreLean.SFCovarianceLoc1
public import CoreLean.WilsonLoop.Core.ConeMeanTransports
public import CoreLean.WilsonLoop.Lattice.Form1SupNorm

/-!
# The averages of a sequence read the iterated averages only on the cones

The averages `Q_j(𝐔)`, `Q'_j(𝐔)` and the forms `B^{(j)}` of a sequence of the Core
(`Continuum Limit Drafts/BALABAN_CORE.tex`, `def:operators`, `def:relative-average-order`,
`def:landau-operators`(iii)) are built from the iterated averages `𝐔^{(l)} = M^l(𝐔)`, `l < j`.
By the locality of the relative average and of the block average (`prop:relative-average`(i),
`eq:block-average`), their values at a bond or a point of `T^{(j)}` read `M^l(𝐔)` only on the cone
below it.  This file states this as a congruence in the iterated averages: two group means
(upstream's `inN`, `log` of `MultiscaleAverages.Mpow`) at two configurations, whose iterated
averages agree on a family of bonds closed under the dependence of the averages, give the same
`Q_j(𝐔)A` and `B^{(j)}` on the family for forms which agree on its bottom, and the same `Q'_j(𝐔)λ`
on a family of sets of sites closed under the blocks.

This is the form in which the operators of a pair of the Core, defined with the average `M` of
`def:average` (logarithm on the ball of radius `r_G`), are compared with upstream's operators,
defined with the holomorphic average (`inN = True`, the series `LogM`): the two averages agree
wherever the first branch of `eq:average` is taken (`Core/PairConcreteCongr.lean`,
`Core/PairConeAverages.lean`).

## Main definitions

* `CoreLean.MultiscaleAverages.AgreeCone h m k inN inN' log log' U J X`: a family of sets `X_l`
  of sites closed under the blocks below `J`, on whose bonds the iterated averages of the two group
  means agree; on it `Q_j`, `Q'_j` and `B^{(j)}` agree (`AgreeCone.Qcomp_apply_eq`,
  `AgreeCone.Qpcomp_apply_eq`, `AgreeCone.Bseq_apply_eq`).  It is reflexive, symmetric and
  monotone in `J` (`AgreeCone.refl`, `AgreeCone.symm`, `AgreeCone.mono`).

## Main statements

* `CoreLean.RelativeAverage.relLog_congr`, `CoreLean.RelativeAverage.Qlin_congr`: the relative
  average at a bond and its linear part depend on the configuration and on the form only on the
  bonds of the box `B(c₋) ∪ B(c₊)` of the bond.
* `CoreLean.RelativeAverage.blockAvg_congr`: the block average at a point depends on the
  configuration only on the bonds of the block and on the `0`-form only on the block.
* `CoreLean.MultiscaleAverages.IsBlockClosed.coneClosed`: the bonds with both ends in a family of
  sets of sites closed under the blocks form a family of bonds closed under the dependence of the
  averages (upstream's `LocalLevels.ConeClosed`).
* `CoreLean.MultiscaleAverages.Qcomp_apply_congr_of_coneClosed`,
  `CoreLean.PairConcrete.Bseq_apply_congr_of_coneClosed`: `Q_j(𝐔)A` and `B^{(j)}` agree on a
  family of bonds closed under the dependence of the averages, on which the iterated averages of
  the two group means at the two configurations agree, and at the bottom of which the forms agree.
* `CoreLean.MultiscaleAverages.AgreeCone.congr_family` transfers agreement to a family with
  the same sites through order `J`.
* `CoreLean.MultiscaleAverages.AgreeCone.Mpow_eq_of_inBoxB`,
  `CoreLean.MultiscaleAverages.AgreeCone.Mpow_eq_of_bm`: on a cone of agreement up to `J`,
  the iterated averages of an order `l < J` agree on the bonds of the box
  `B(L y) ∪ B(L (y + e_κ))` of a bond `(y, κ)` of `T^{(l+1)}` with both ends in the cone, and on
  the bonds of the block `B(L y)` of a point `y` of the cone.
* `CoreLean.SequenceOperators.Qpcomp_apply_congr_of_isBlockClosed`: `Q'_j(𝐔)λ` agrees on a family
  of sets of sites closed under the blocks, on whose bonds the iterated averages agree, and at the
  bottom of which the `0`-forms agree.

## Implementation notes

* **One congruence.**  Upstream proves the locality in the configuration `𝐔` and in the form for
  the holomorphic average (`SFLocality.Qcomp_local`, `SFLocality.Qpcomp_local`,
  `SFLocality.Qcomp_congrB`, `WalkLocal.retained_pair_Bseq_local`, with `4h + 4 ≤ nn` at every
  scale).  The congruences here vary the group mean, the configuration and the form at once, with
  the hypothesis on the iterated averages themselves; the induction runs over upstream's families
  `LocalLevels.ConeClosed` (for `Q_j` and `B^{(j)}`) and our `MultiscaleAverages.IsBlockClosed`
  (for `Q'_j`), with `4h + 2 ≤ nn` below the top scale only
  (`CoreLean.MultiscaleAverages.four_mul_add_two_le_nn`).

## References

* Core, `def:average`, `eq:block-average`, `prop:relative-average`(i),
  `def:relative-average-order`, `def:operators`, `def:landau-operators`(iii).
-/

@[expose] public section

noncomputable section

namespace CoreLean

variable {N : ℕ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

open MultiscaleAverages RelativeAverage AxialReference BlockHolonomies BlockPaths

/-! ### Locality at one bond and at one point -/

namespace RelativeAverage

variable {n : ℕ} [NeZero n] {h : ℕ} {y : Site n} {μ : Fin 4}

/-- **Locality of the relative average** (Core, `prop:relative-average`(i)):
`(1/i) log 𝓜_V(B)(c)` at the bond `c` from `y` in the direction `μ` depends on the configuration
`V` and on the form `B` only on the bonds of the box `B(c₋) ∪ B(c₊)` of `c`. -/
theorem relLog_congr (hn : 4 * h + 2 ≤ n) {V V' : Config N n} {B B' : Fin 4 → Site n → Mat}
    (hV : ∀ ρ z, BoxBond y h μ ρ z → V ρ z = V' ρ z)
    (hB : ∀ ρ z, BoxBond y h μ ρ z → B ρ z = B' ρ z) :
    relLog V B y μ h = relLog V' B' y μ h := by
  simp only [relLog]
  rw [relAvg_local hn fun ρ z h₁ h₂ ↦ ⟨hV ρ z ⟨h₁, h₂⟩, hB ρ z ⟨h₁, h₂⟩⟩]

/-- **Locality of the linear part of the relative average** (Core, `prop:relative-average`(i),
`eq:linear-part`): `Q(V)B` at the bond `c` depends on `V` and on `B` only on the bonds of the box
`B(c₋) ∪ B(c₊)` of `c`. -/
theorem Qlin_congr (hn : 4 * h + 2 ≤ n) {V V' : Config N n} {B B' : Fin 4 → Site n → Mat}
    (hV : ∀ ρ z, BoxBond y h μ ρ z → V ρ z = V' ρ z)
    (hB : ∀ ρ z, BoxBond y h μ ρ z → B ρ z = B' ρ z) :
    Qlin V y μ h B = Qlin V' y μ h B' := by
  have hf : (fun B ↦ relLog V B y μ h) = fun B ↦ relLog V' B y μ h :=
    funext fun _ ↦ relLog_congr hn hV fun _ _ _ ↦ rfl
  rw [Qlin_box' V hn hB]
  unfold Qlin
  rw [hf]

/-- **Locality of the block average** (Core, `eq:block-average`): `(Q'(V)λ)(y)` depends on the
configuration `V` only on the bonds with both ends in the block `B(y)`, through the transports
`V(y, x)` (`RelativeAverage.trans_local`), and on the `0`-form `λ` only on the block. -/
theorem blockAvg_congr (hn : 4 * h + 2 ≤ n) {V V' : Config N n} {lam lam' : Site n → Mat}
    (hV : ∀ ρ z, Bm y h z → Bm y h (z + unit n ρ) → V ρ z = V' ρ z)
    (hlam : ∀ z ∈ RegB y h, lam z = lam' z) :
    blockAvg V lam y h = blockAvg V' lam' y h := by
  unfold blockAvg
  refine congrArg _ (Finset.sum_congr rfl fun x _ ↦ ?_)
  rw [trans_local hn hV, hlam _ ⟨offP h x, offP_inM h x, rfl⟩]

end RelativeAverage

/-! ### The cones -/

namespace MultiscaleAverages

variable {h m k : ℕ}

/-- **The bonds of a family of sets closed under the blocks** form a family closed under the
dependence of the averages (upstream's `LocalLevels.ConeClosed`): if the sets `X_l` of sites of
`T^{(l)}`, `l ≤ J ≤ k`, are closed under the blocks (`IsBlockClosed`), then the box
`B(c₋) ∪ B(c₊)` of a bond `c` of `T^{(l+1)}` with both ends in `X_{l+1}` consists of points of
`X_l`. -/
theorem IsBlockClosed.coneClosed {J : ℕ} (hJ : J ≤ k) {X : ∀ l, Set (Site (nn h m k l))}
    (hX : IsBlockClosed J X) :
    LocalLevels.ConeClosed h m k (fun l ↦ Form1.bondsIn (· ∈ X l)) J := by
  intro l hl κ y hy ρ z hz hz'
  exact ⟨mem_of_inBoxB_up (by omega) (hX l hl y hy.1) (hX l hl _ hy.2) hz,
    mem_of_inBoxB_up (by omega) (hX l hl y hy.1) (hX l hl _ hy.2) hz'⟩

variable {inN inN' : (Matrix (Fin N) (Fin N) ℂ)ˣ → Prop}
  {log log' : (Matrix (Fin N) (Fin N) ℂ)ˣ → Matrix (Fin N) (Fin N) ℂ} {U U' : Config N (nn h m k 0)}

/-- **`Q_j(𝐔)A` reads the iterated averages and the form only on the cone** (Core,
`eq:composite-linear-part`, `prop:relative-average`(i)): let `Fam_l`, `l ≤ K ≤ k`, be a family of
bonds of `T^{(l)}` closed under the dependence of the averages (`LocalLevels.ConeClosed`).  If the
iterated averages `M^l(𝐔)` and `M'^l(𝐔')` of two group means at two configurations agree on
`Fam_l` for every `l < K`, and the `1`-forms `A`, `A'` agree on `Fam_0`, then `Q_j(𝐔)A` and
`Q'_j(𝐔')A'` agree on `Fam_j`, `j ≤ K`.

This contains the locality in the configuration (upstream's `SFLocality.Qcomp_local`) and in the
form (`SFLocality.Qcomp_congrB`) for the holomorphic average, and the locality in the group
mean. -/
theorem Qcomp_apply_congr_of_coneClosed {K : ℕ} (hK : K ≤ k)
    {Fam : ∀ l, Set (Fin 4 × Site (nn h m k l))} (hFam : LocalLevels.ConeClosed h m k Fam K)
    (hM : ∀ l < K, ∀ b ∈ Fam l,
      Mpow h m k inN log U l b.1 b.2 = Mpow h m k inN' log' U' l b.1 b.2)
    {A A' : Form1 N (nn h m k 0)} (hA : ∀ b ∈ Fam 0, A b.1 b.2 = A' b.1 b.2) :
    ∀ j ≤ K, ∀ b ∈ Fam j,
      Qcomp h m k inN log U j A b.1 b.2 = Qcomp h m k inN' log' U' j A' b.1 b.2
  | 0, _, b, hb => hA b hb
  | j + 1, hj, (κ, y), hb => by
    have hbox : ∀ ρ z, BoxBond (up h m k j y) h κ ρ z → (ρ, z) ∈ Fam j :=
      fun ρ z hz ↦ hFam j (by omega) κ y hb ρ z hz.1 hz.2
    rw [Qcomp_succ, LinearMap.comp_apply, Qstep_apply, Qcomp_succ, LinearMap.comp_apply,
      Qstep_apply]
    exact Qlin_congr (CoreLean.MultiscaleAverages.four_mul_add_two_le_nn h m k j (by omega))
      (fun ρ z hz ↦ hM j (by omega) _ (hbox ρ z hz))
      fun ρ z hz ↦ Qcomp_apply_congr_of_coneClosed hK hFam hM hA j (by omega) _ (hbox ρ z hz)

end MultiscaleAverages

namespace PairConcrete

open MultiscaleAverages

variable {h m k : ℕ} {inN inN' : (Matrix (Fin N) (Fin N) ℂ)ˣ → Prop}
  {log log' : (Matrix (Fin N) (Fin N) ℂ)ˣ → Matrix (Fin N) (Fin N) ℂ} {U U' : Config N (nn h m k 0)}

/-- **`B^{(j)}` reads the iterated averages and the initial form only on the cone** (Core,
`def:relative-average-order`, `prop:relative-average`(i)): let `Fam_l`, `l ≤ K ≤ k`, be a family
of bonds of `T^{(l)}` closed under the dependence of the averages (`LocalLevels.ConeClosed`).  If
the iterated averages `M^l(𝐔)` and `M'^l(𝐔')` of two group means at two configurations agree on
`Fam_l` for every `l < K`, and the initial forms `B^{(0)}`, `B'^{(0)}` agree on `Fam_0`, then the
forms `B^{(j)}` and `B'^{(j)}` agree on `Fam_j`, `j ≤ K`.

This contains the locality in the configuration of upstream's
`WalkLocal.retained_pair_Bseq_local`. -/
theorem Bseq_apply_congr_of_coneClosed {K : ℕ} (hK : K ≤ k)
    {Fam : ∀ l, Set (Fin 4 × Site (nn h m k l))} (hFam : LocalLevels.ConeClosed h m k Fam K)
    (hM : ∀ l < K, ∀ b ∈ Fam l,
      Mpow h m k inN log U l b.1 b.2 = Mpow h m k inN' log' U' l b.1 b.2)
    {B₀ B₀' : Form1 N (nn h m k 0)} (hB₀ : ∀ b ∈ Fam 0, B₀ b.1 b.2 = B₀' b.1 b.2) :
    ∀ j ≤ K, ∀ b ∈ Fam j,
      Bseq h m k inN log U B₀ j b.1 b.2 = Bseq h m k inN' log' U' B₀' j b.1 b.2
  | 0, _, b, hb => hB₀ b hb
  | j + 1, hj, (κ, y), hb => by
    have hbox : ∀ ρ z, BoxBond (up h m k j y) h κ ρ z → (ρ, z) ∈ Fam j :=
      fun ρ z hz ↦ hFam j (by omega) κ y hb ρ z hz.1 hz.2
    exact relLog_congr (CoreLean.MultiscaleAverages.four_mul_add_two_le_nn h m k j (by omega))
      (fun ρ z hz ↦ hM j (by omega) _ (hbox ρ z hz))
      fun ρ z hz ↦ Bseq_apply_congr_of_coneClosed hK hFam hM hB₀ j (by omega) _ (hbox ρ z hz)

end PairConcrete

namespace SequenceOperators

open MultiscaleAverages

variable {h m k : ℕ} {inN inN' : (Matrix (Fin N) (Fin N) ℂ)ˣ → Prop}
  {log log' : (Matrix (Fin N) (Fin N) ℂ)ˣ → Matrix (Fin N) (Fin N) ℂ} {U U' : Config N (nn h m k 0)}

/-- **`Q'_j(𝐔)λ` reads the iterated averages and the `0`-form only on the cone** (Core,
`eq:block-average`, `def:operators`(i)): let `X_l`, `l ≤ J ≤ k`, be sets of sites of `T^{(l)}`
closed under the blocks (`IsBlockClosed`).  If the iterated averages `M^l(𝐔)` and `M'^l(𝐔')` of two
group means at two configurations agree on the bonds with both ends in `X_l` for every `l < J`,
and the `0`-forms `λ`, `λ'` agree on `X_0`, then `Q'_j(𝐔)λ` and `Q'_j(𝐔')λ'` agree on `X_j`,
`j ≤ J`.

This contains the locality in the configuration of upstream's `SFLocality.Qpcomp_local`. -/
theorem Qpcomp_apply_congr_of_isBlockClosed {J : ℕ} (hJ : J ≤ k)
    {X : ∀ l, Set (Site (nn h m k l))} (hX : IsBlockClosed J X)
    (hM : ∀ l < J, ∀ b ∈ Form1.bondsIn (· ∈ X l),
      Mpow h m k inN log U l b.1 b.2 = Mpow h m k inN' log' U' l b.1 b.2)
    {lam lam' : Form0 N (nn h m k 0)} (hlam : ∀ y ∈ X 0, lam y = lam' y) :
    ∀ j ≤ J, ∀ y ∈ X j, Qpcomp h m k inN log U j lam y = Qpcomp h m k inN' log' U' j lam' y
  | 0, _, y, hy => hlam y hy
  | j + 1, hj, y, hy => by
    have hblock : RegB (up h m k j y) h ⊆ X j := hX j (by omega) y hy
    rw [Qpcomp_succ, LinearMap.comp_apply, QpStep_apply, Qpcomp_succ, LinearMap.comp_apply,
      QpStep_apply]
    exact blockAvg_congr (CoreLean.MultiscaleAverages.four_mul_add_two_le_nn h m k j (by omega))
      (fun ρ z hz hz' ↦ hM j (by omega) (ρ, z)
        ⟨hblock (mem_regB_of_bm hz), hblock (mem_regB_of_bm hz')⟩)
      fun z hz ↦ Qpcomp_apply_congr_of_isBlockClosed hJ hX hM hlam j (by omega) z (hblock hz)

end SequenceOperators

/-! ### Cones of agreement -/

namespace MultiscaleAverages

open SequenceOperators PairConcrete

variable (h m k : ℕ) (inN inN' : (Matrix (Fin N) (Fin N) ℂ)ˣ → Prop)
  (log log' : (Matrix (Fin N) (Fin N) ℂ)ˣ → Matrix (Fin N) (Fin N) ℂ) (U : Config N (nn h m k 0))

/-- **A cone of agreement of two group means below the scale `J`** (Core, `def:average`,
`lem:average`(ii)): a family of sets `X_l` of sites of `T^{(l)}` closed under the blocks below
`J` (`IsBlockClosed`), on whose bonds the iterated averages `M^l(𝐔)`, `l < J`, of the group means
`(inN, log)` and `(inN', log')` agree.  On such a cone `Q_j(𝐔)`, `Q'_j(𝐔)` and `B^{(j)}`, `j ≤ J`,
of the two group means agree (`AgreeCone.Qcomp_apply_eq`, `AgreeCone.Qpcomp_apply_eq`,
`AgreeCone.Bseq_apply_eq`). -/
structure AgreeCone (J : ℕ) (X : ∀ l, Set (Site (nn h m k l))) : Prop where
  /-- The family is closed under the blocks below `J`. -/
  isBlockClosed : IsBlockClosed J X
  /-- The iterated averages agree on the bonds of the family below `J`. -/
  Mpow_eq : ∀ l < J, ∀ b ∈ Form1.bondsIn (· ∈ X l),
    Mpow h m k inN log U l b.1 b.2 = Mpow h m k inN' log' U l b.1 b.2

namespace AgreeCone

variable {h m k inN inN' log log' U} {J : ℕ} {X : ∀ l, Set (Site (nn h m k l))}

/-- A family closed under the blocks is a cone of agreement of a group mean with itself. -/
theorem refl (hX : IsBlockClosed J X) : AgreeCone h m k inN inN log log U J X :=
  ⟨hX, fun _ _ _ _ ↦ rfl⟩

/-- Agreement on a cone is symmetric in the two group means. -/
theorem symm (hX : AgreeCone h m k inN inN' log log' U J X) :
    AgreeCone h m k inN' inN log' log U J X :=
  ⟨hX.isBlockClosed, fun l hl b hb ↦ (hX.Mpow_eq l hl b hb).symm⟩

/-- A cone of agreement up to `J` is a cone of agreement up to every `J' ≤ J`. -/
theorem mono {J' : ℕ} (hJ : J' ≤ J) (hX : AgreeCone h m k inN inN' log log' U J X) :
    AgreeCone h m k inN inN' log log' U J' X :=
  ⟨hX.isBlockClosed.mono hJ, fun l hl ↦ hX.Mpow_eq l (by omega)⟩

/-- Agreement of the averages of `def:average` on a cone through order `J` transfers to
any family with the same sites at each level through `J` (Core, `lem:average`(ii)). -/
theorem congr_family {Y : ∀ l, Set (Site (nn h m k l))}
    (hX : AgreeCone h m k inN inN' log log' U J X) (hXY : ∀ l ≤ J, X l = Y l) :
    AgreeCone h m k inN inN' log log' U J Y where
  isBlockClosed := hX.isBlockClosed.congr hXY
  Mpow_eq l hl := by
    rw [← hXY l hl.le]
    exact hX.Mpow_eq l hl

/-- On a cone of agreement, `Q_j(𝐔)A` of the two group means agree at the bonds with both ends in
`X_j`, `j ≤ J ≤ k`. -/
theorem Qcomp_apply_eq (hX : AgreeCone h m k inN inN' log log' U J X) (hJ : J ≤ k)
    (A : Form1 N (nn h m k 0)) {j : ℕ} (hj : j ≤ J) {b : Fin 4 × Site (nn h m k j)}
    (hb : b ∈ Form1.bondsIn (· ∈ X j)) :
    Qcomp h m k inN log U j A b.1 b.2 = Qcomp h m k inN' log' U j A b.1 b.2 :=
  Qcomp_apply_congr_of_coneClosed hJ (hX.isBlockClosed.coneClosed hJ) hX.Mpow_eq
    (fun _ _ ↦ rfl) j hj b hb

/-- On a cone of agreement, the forms `B^{(j)}` of the two group means agree at the bonds with
both ends in `X_j`, `j ≤ J ≤ k`. -/
theorem Bseq_apply_eq (hX : AgreeCone h m k inN inN' log log' U J X) (hJ : J ≤ k)
    (B₀ : Form1 N (nn h m k 0)) {j : ℕ} (hj : j ≤ J) {b : Fin 4 × Site (nn h m k j)}
    (hb : b ∈ Form1.bondsIn (· ∈ X j)) :
    Bseq h m k inN log U B₀ j b.1 b.2 = Bseq h m k inN' log' U B₀ j b.1 b.2 :=
  Bseq_apply_congr_of_coneClosed hJ (hX.isBlockClosed.coneClosed hJ) hX.Mpow_eq
    (fun _ _ ↦ rfl) j hj b hb

/-- On a cone of agreement, `Q'_j(𝐔)λ` of the two group means agree on `X_j`, `j ≤ J ≤ k`. -/
theorem Qpcomp_apply_eq (hX : AgreeCone h m k inN inN' log log' U J X) (hJ : J ≤ k)
    (lam : Form0 N (nn h m k 0)) {j : ℕ} (hj : j ≤ J) {y : Site (nn h m k j)} (hy : y ∈ X j) :
    Qpcomp h m k inN log U j lam y = Qpcomp h m k inN' log' U j lam y :=
  Qpcomp_apply_congr_of_isBlockClosed hJ hX.isBlockClosed hX.Mpow_eq (fun _ _ ↦ rfl) j hj y hy

/-- **On a cone of agreement the averages agree on the box of a bond of the cone**: if the sets
`X_l` form a cone of agreement up to `J ≤ k` of two group means, then for `l < J` the iterated
averages of the order `l` agree on the bonds of the box `B(L y) ∪ B(L (y + e_κ))` (`InBoxB`,
upstream's `B¹(c)`) of a bond `c = (y, κ)` of `T^{(l+1)}` whose ends `y`, `y + e_κ` lie in
`X_{l+1}`. -/
theorem Mpow_eq_of_inBoxB (hX : AgreeCone h m k inN inN' log log' U J X) (hJ : J ≤ k) {l : ℕ}
    (hl : l < J) {y : Site (nn h m k (l + 1))} {κ : Fin 4} (hy : y ∈ X (l + 1))
    (hy' : y + unit _ κ ∈ X (l + 1)) {b : Fin 4 × Site (nn h m k l)}
    (hb : b ∈ Form1.bondsIn (InBoxB (up h m k l y) h κ)) :
    Mpow h m k inN log U l b.1 b.2 = Mpow h m k inN' log' U l b.1 b.2 :=
  hX.Mpow_eq l hl b (hX.isBlockClosed.coneClosed hJ l hl κ y ⟨hy, hy'⟩ b.1 b.2 hb.1 hb.2)

/-- **On a cone of agreement the averages agree on the block of a point of the cone**: if the sets
`X_l` form a cone of agreement up to `J` of two group means, then for `l < J` the iterated averages
of the order `l` agree on the bonds of the block `B(L y)` of a point `y ∈ X_{l+1}`. -/
theorem Mpow_eq_of_bm (hX : AgreeCone h m k inN inN' log log' U J X) {l : ℕ} (hl : l < J)
    {y : Site (nn h m k (l + 1))} (hy : y ∈ X (l + 1)) {b : Fin 4 × Site (nn h m k l)}
    (hb : b ∈ Form1.bondsIn (Bm (up h m k l y) h)) :
    Mpow h m k inN log U l b.1 b.2 = Mpow h m k inN' log' U l b.1 b.2 :=
  hX.Mpow_eq l hl b ⟨hX.isBlockClosed l hl y hy (mem_regB_of_bm hb.1),
    hX.isBlockClosed l hl y hy (mem_regB_of_bm hb.2)⟩

end AgreeCone

end MultiscaleAverages

end CoreLean
