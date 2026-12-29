module

public import CoreLean.RegularTermsMono

/-!
# The clauses of a family of regular terms one term at a time, and the covariance of the sum

Core `def:regular-terms` (upstream's `RetainedSmallField.RegularTerms`) asks seven things of a
family of terms `𝐄(X, q, z)`.  Six of them concern the terms one domain at a time: (i) locality
and analyticity, (ii) gauge invariance, (iii) the bound, (v), (vi) the covariance of each term
under the translations of `Ma_jℤ⁴` and the signed permutations, and upstream's (vii), the
independence of the boundary entries.  The seventh, (iv), concerns the sums of the terms over the
whole torus at the minimal configurations of the sequence `Ω_1 = ⋯ = Ω_j = 𝕋`: they are invariant
under the isometries of the torus which map `T^{(j)}` onto itself.

The two kinds of clauses are proved differently.  For the family of order zero (Supplement
`S-lem:zero-order-family`) the first six are properties of the explicit terms (Core
`lem:pair-terms`).  The Supplement obtains (iv) from the whole family of the step, letting its
threshold `ε^f` tend to `0`; we derive it instead from [WL] `eq:zero-coupling-family`, the identity
`Σ_z 𝐄(U, z) = log Z^{(j)}(U) - const` at the minimal configurations, and the symmetry of
`Z^{(j)}`, which is our own route.  This file separates the clauses: `LocalRegularTerms` is a
family with the six clauses, `SumCovariant` is (iv), and `sumCovariant_of_sum_eq` reduces (iv) to
an identity of the sum with a function invariant under the isometries.

## Main definitions

* `CoreLean.WilsonLoop.SumCovariant`: `def:regular-terms`(iv) for a family of terms.
* `CoreLean.WilsonLoop.IsSmallMinimal`: a minimal configuration of `Ω_1 = ⋯ = Ω_j = 𝕋` for real
  data `e^{iB}` with `‖B‖_∞ ≤ ε`, the configurations of (iv).
* `CoreLean.WilsonLoop.LocalRegularTerms`: the clauses (i)–(iii), (v)–(vii) of
  `def:regular-terms`.
* `CoreLean.WilsonLoop.LocalRegularTerms.toRegularTerms`: with (iv), a family of regular terms;
  `CoreLean.RetainedSmallField.RegularTerms.toLocalRegularTerms`: conversely.
* `CoreLean.WilsonLoop.LocalRegularTerms.mono`: the same family with smaller radii `α₀`, `α₁` and a
  larger bound `E₀` (upstream's `RegularTerms.mono` has the radii); `SumCovariant.mono`.

## Main statements

* `CoreLean.WilsonLoop.sumCovariant_of_sum_eq`: **(iv) from an identity of the sum** with a
  function `f` of the configurations, at the minimal configurations for the data `e^{iB}` near
  `1`, when `f` is invariant under the isometries there and the isometries map these minimal
  configurations to minimal configurations for data `e^{iB'}` near `1`.

## Implementation notes

The reduction does not use the hypothesis of (iv) that the pairs of `U` and of `rU` lie in the
pair spaces: it gives the invariance of the sum at all the minimal configurations of small data.

## References

* Core `def:regular-terms`, `lem:pair-terms`; [WL] `lem:zero-coupling-family`; Supplement
  `S-lem:zero-order-family`.
-/

@[expose] public section

open Set
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean

open Lattices SeqDom SequenceAverages SequenceIndex RetainedVariational RetainedGauge
  RetainedSmallField

namespace WilsonLoop

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} {S : SeqDom} {hG : G.LieInput}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

/-- **`def:regular-terms`(iv) for a family of terms**: the sum of the terms over the points of
`T^{(j)}` is invariant under the isometries `r` of the torus which map `T^{(j)}` onto itself
(`TorusIsometry`), at the minimal configurations `U` of the sequence `Ω_1 = ⋯ = Ω_j = 𝕋`
(`fullSeq`, with the constant `a^v_0` of `Q`) for the data `e^{iB}`, `B` real with `‖B‖_∞ ≤ ε`, at
which the pairs of `U` and of `rU` lie in the pair spaces.  This is the field
`RegularTerms.sum_covariant` of upstream's definition. -/
def SumCovariant (Q : PairSetting hG S) (j : ℕ) (α₀ α₁ : ℝ) (E : TermFamily (N := N) S) : Prop :=
  ∀ hj : j ≤ S.k, ∃ ε : ℝ, 0 < ε ∧ ∀ (r : TorusIsometry S j)
    (B : LBond (fullSeq S j hj) → Mat), (∀ c, B c ∈ G.lie) → (∀ c, ‖B c‖ ≤ ε) →
    ∀ U : Config N (SequenceAverages.N0 S),
      MinimalField (fullSeq S j hj) hG Q.P.aV0 (fun c ↦ expU (Complex.I • B c)) U →
      (∀ X, IsLocDomain S j X → currentPair S hG X U ∈ pairSpace₂ Q j X α₀ α₁) →
      (∀ X, IsLocDomain S j X →
        currentPair S hG X (isometryConfig S r U) ∈ pairSpace₂ Q j X α₀ α₁) →
      ∑ᶠ (z : Tor (ellT S.L S.mT)) (_ : z ∈ S.TL j), regularSumAt hG j E (isometryConfig S r U) z =
        ∑ᶠ (z : Tor (ellT S.L S.mT)) (_ : z ∈ S.TL j), regularSumAt hG j E U z

/-- `def:regular-terms`(iv) passes to smaller radii of the pair spaces. -/
theorem SumCovariant.mono {Q : PairSetting hG S} {j : ℕ} {α₀ α₁ α₀' α₁' : ℝ}
    {E : TermFamily (N := N) S} (h : SumCovariant Q j α₀ α₁ E) (h₀ : α₀' ≤ α₀) (h₁ : α₁' ≤ α₁) :
    SumCovariant Q j α₀' α₁' E := fun hj ↦
  let ⟨ε, hε, h⟩ := h hj
  ⟨ε, hε, fun r B hB hBε U hU hX hrX ↦ h r B hB hBε U hU
    (fun X hXj ↦ pairSpace_mono h₀ h₁ (hX X hXj)) fun X hXj ↦ pairSpace_mono h₀ h₁ (hrX X hXj)⟩

variable (S) (hG) in
/-- **A minimal configuration for small real data** (the configurations of
`def:regular-terms`(iv) and Core `lem:minimal-sums`): `U` is a minimal configuration of the
sequence `Ω_1 = ⋯ = Ω_j = 𝕋` (upstream's `MinimalField` of `fullSeq`, with the constant `a`) for
the data `e^{iB}` of a real field `B` on the bonds of the layers with `‖B‖_∞ ≤ ε`. -/
def IsSmallMinimal (j : ℕ) (hj : j ≤ S.k) (a ε : ℝ) (U : Config N (SequenceAverages.N0 S)) :
    Prop :=
  ∃ B : LBond (fullSeq S j hj) → Mat, (∀ c, B c ∈ G.lie) ∧ (∀ c, ‖B c‖ ≤ ε) ∧
    MinimalField (fullSeq S j hj) hG a (fun c ↦ expU (Complex.I • B c)) U

omit [NeZero N] in
theorem IsSmallMinimal.mono {j : ℕ} {hj : j ≤ S.k} {a ε ε' : ℝ}
    {U : Config N (SequenceAverages.N0 S)} (h : IsSmallMinimal S hG j hj a ε U) (hε : ε ≤ ε') :
    IsSmallMinimal S hG j hj a ε' U :=
  let ⟨B, hB, hBε, hU⟩ := h
  ⟨B, hB, fun c ↦ (hBε c).trans hε, hU⟩

/-- **The clauses of `def:regular-terms` which concern the terms one domain at a time**: (i)
locality and analyticity, (ii) gauge invariance, (iii) the bound, (v) the covariance under the
translations of `Ma_jℤ⁴`, (vi) the covariance under the signed permutations at the real pairs,
and (vii) the independence of the entries at the bonds which are not interior (upstream's
`RegularTerms`, without its clause (iv), `SumCovariant`).  With (iv) it is a family of regular
terms (`LocalRegularTerms.toRegularTerms`). -/
structure LocalRegularTerms (Q : PairSetting hG S) (j : ℕ) (α₀ α₁ E₀ κ : ℝ) where
  /-- The terms `𝐄(X, ·, z)`. -/
  E : TermFamily (N := N) S
  /-- (i) Locality and analyticity. -/
  holo : ∀ X, IsLocDomain S j X → ∀ z ∈ S.TL j ∩ X,
    HolomorphicOnPairs S G (fun q ↦ E X q z) (pairSpace₂ Q j X α₀ α₁)
  /-- (ii) Gauge invariance. -/
  gauge_inv : ∀ X, IsLocDomain S j X → ∀ z ∈ S.TL j ∩ X, ∀ q ∈ pairSpace₂ Q j X α₀ α₁,
    ∀ w : Site (SequenceAverages.N0 S) → Matˣ, (∀ x, w x ∈ G.carrier) →
      E X (gaugePair S w q) z = E X q z
  /-- (iii) The bound. -/
  bound : ∀ X, IsLocDomain S j X → ∀ z ∈ S.TL j ∩ X, ∀ q ∈ pairSpace₂ Q j X α₀ α₁,
    ‖E X q z‖ ≤ E₀ * Real.exp (-κ * linearSize S j X)
  /-- (v) Covariance of the terms under the translations by vectors of `Ma_j ℤ⁴`. -/
  grid_covariant : ∀ t : Site (SequenceAverages.N0 S), Blocks.InLat S.L (S.mM + j) t →
    ∀ X, IsLocDomain S j X → SmallLift S X → ∀ z ∈ S.TL j ∩ X, ∀ q ∈ pairSpace₂ Q j X α₀ α₁,
      translatePair S t q ∈ pairSpace₂ Q j _ α₀ α₁ →
      E _ (translatePair S t q) (z + S.ef t) = E X q z
  /-- (vi) Covariance of the terms under the permutations of the coordinates (all signs positive),
  at the real pairs. -/
  perm_covariant : ∀ P : SignedPerm, (∀ μ, P.neg μ = false) → ∀ X, IsLocDomain S j X →
    ∀ z ∈ S.TL j ∩ X,
    ∀ q ∈ pairSpace₂ Q j X α₀ α₁, (∀ b, q.1 b ∈ G.carrier) → (∀ b, q.2 b ∈ G.lie) →
      permutePair S P q ∈ pairSpace₂ Q j _ α₀ α₁ →
      E _ (permutePair S P q) (P.applyT z) = E X q z
  /-- (vii) The terms do not depend on the second entry at the bonds of `X` which are not
  interior. -/
  interior_local : ∀ X, IsLocDomain S j X → ∀ z ∈ S.TL j ∩ X, ∀ q ∈ pairSpace₂ Q j X α₀ α₁,
    ∀ q' ∈ pairSpace₂ Q j X α₀ α₁, q.1 = q'.1 →
      (∀ b : XBonds S X, IsInteriorBond S (fineSet S X) b.val.1 b.val.2 → q.2 b = q'.2 b) →
        E X q z = E X q' z

namespace LocalRegularTerms

variable {Q : PairSetting hG S} {j : ℕ} {α₀ α₁ E₀ κ : ℝ}

/-- **A family with the clauses one term at a time and the covariance of the sum is a family of
regular terms** (Core `def:regular-terms`). -/
def toRegularTerms (T : LocalRegularTerms Q j α₀ α₁ E₀ κ) (h : SumCovariant Q j α₀ α₁ T.E) :
    RegularTerms Q j α₀ α₁ E₀ κ where
  E := T.E
  holo := T.holo
  gauge_inv := T.gauge_inv
  bound := T.bound
  sum_covariant := h
  grid_covariant := T.grid_covariant
  perm_covariant := T.perm_covariant
  interior_local := T.interior_local

@[simp]
theorem toRegularTerms_E (T : LocalRegularTerms Q j α₀ α₁ E₀ κ) (h : SumCovariant Q j α₀ α₁ T.E) :
    (T.toRegularTerms h).E = T.E :=
  rfl

/-- **The same family with other constants**: smaller radii `α₀`, `α₁` of the pair spaces and a
larger bound `E₀`. -/
def mono {α₀' α₁' E₀' : ℝ} (T : LocalRegularTerms Q j α₀ α₁ E₀ κ) (h₀ : α₀' ≤ α₀) (h₁ : α₁' ≤ α₁)
    (hE : E₀ ≤ E₀') : LocalRegularTerms Q j α₀' α₁' E₀' κ where
  E := T.E
  holo X hX z hz := (T.holo X hX z hz).mono (pairSpace_mono h₀ h₁)
  gauge_inv X hX z hz q hq := T.gauge_inv X hX z hz q (pairSpace_mono h₀ h₁ hq)
  bound X hX z hz q hq := (T.bound X hX z hz q (pairSpace_mono h₀ h₁ hq)).trans
    (mul_le_mul_of_nonneg_right hE (Real.exp_pos _).le)
  grid_covariant t ht X hX hs z hz q hq hq' :=
    T.grid_covariant t ht X hX hs z hz q (pairSpace_mono h₀ h₁ hq) (pairSpace_mono h₀ h₁ hq')
  perm_covariant p hp X hX z hz q hq h h' hq' :=
    T.perm_covariant p hp X hX z hz q (pairSpace_mono h₀ h₁ hq) h h' (pairSpace_mono h₀ h₁ hq')
  interior_local X hX z hz q hq q' hq' :=
    T.interior_local X hX z hz q (pairSpace_mono h₀ h₁ hq) q' (pairSpace_mono h₀ h₁ hq')

@[simp]
theorem mono_E {α₀' α₁' E₀' : ℝ} (T : LocalRegularTerms Q j α₀ α₁ E₀ κ) (h₀ : α₀' ≤ α₀)
    (h₁ : α₁' ≤ α₁) (hE : E₀ ≤ E₀') : (T.mono h₀ h₁ hE).E = T.E :=
  rfl

end LocalRegularTerms

end WilsonLoop

namespace RetainedSmallField.RegularTerms

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} {S : SeqDom} {hG : G.LieInput}
  {Q : PairSetting hG S} {j : ℕ} {α₀ α₁ E₀ κ : ℝ}

/-- The clauses of a family of regular terms one term at a time. -/
def toLocalRegularTerms (T : RegularTerms Q j α₀ α₁ E₀ κ) :
    WilsonLoop.LocalRegularTerms Q j α₀ α₁ E₀ κ where
  E := T.E
  holo := T.holo
  gauge_inv := T.gauge_inv
  bound := T.bound
  grid_covariant := T.grid_covariant
  perm_covariant := T.perm_covariant
  interior_local := T.interior_local

@[simp]
theorem toLocalRegularTerms_E (T : RegularTerms Q j α₀ α₁ E₀ κ) : T.toLocalRegularTerms.E = T.E :=
  rfl

/-- The sum of a family of regular terms is covariant (`def:regular-terms`(iv)). -/
theorem sumCovariant (T : RegularTerms Q j α₀ α₁ E₀ κ) : WilsonLoop.SumCovariant Q j α₀ α₁ T.E :=
  T.sum_covariant

@[simp]
theorem toRegularTerms_toLocalRegularTerms (T : RegularTerms Q j α₀ α₁ E₀ κ) :
    T.toLocalRegularTerms.toRegularTerms T.sumCovariant = T :=
  rfl

end RetainedSmallField.RegularTerms

namespace WilsonLoop

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} {S : SeqDom} {hG : G.LieInput}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

@[simp]
theorem LocalRegularTerms.toLocalRegularTerms_toRegularTerms {Q : PairSetting hG S} {j : ℕ}
    {α₀ α₁ E₀ κ : ℝ} (T : LocalRegularTerms Q j α₀ α₁ E₀ κ) (h : SumCovariant Q j α₀ α₁ T.E) :
    (T.toRegularTerms h).toLocalRegularTerms = T :=
  rfl

/-- **The covariance of the sum from an identity of the sum** (Core `def:regular-terms`(iv)): if at
the minimal configurations `U` for small real data (`IsSmallMinimal`) the sum of the terms over
the points of `T^{(j)}` is `f(U)` (`hE`), if `f(rU) = f(U)` at these configurations for the
isometries `r` of the torus which map `T^{(j)}` onto itself (`hf`), and if these isometries map
the minimal configurations for data small enough to minimal configurations for data as small as
wanted (`hmin`), then the sum is covariant.

With `f = log Z^{(j)} - const` this is our route to (iv) for the family of order zero, from [WL]
`eq:zero-coupling-family` (`ZeroCouplingSetting.IsNormalisationFamily.sumCovariant`); the
Supplement's proof of `S-lem:zero-order-family`(iv) goes instead through the limit of vanishing
threshold of the whole family.  The conclusion holds without the hypothesis of (iv) that the pairs
lie in the pair spaces. -/
theorem sumCovariant_of_sum_eq {Q : PairSetting hG S} {j : ℕ} {α₀ α₁ : ℝ}
    {E : TermFamily (N := N) S} (f : Config N (SequenceAverages.N0 S) → ℂ)
    (hE : ∀ hj : j ≤ S.k, ∃ ε : ℝ, 0 < ε ∧ ∀ U : Config N (SequenceAverages.N0 S),
      IsSmallMinimal S hG j hj Q.P.aV0 ε U →
      ∑ᶠ (z : Tor (ellT S.L S.mT)) (_ : z ∈ S.TL j), regularSumAt hG j E U z = f U)
    (hf : ∀ hj : j ≤ S.k, ∃ ε : ℝ, 0 < ε ∧ ∀ (r : TorusIsometry S j)
      (U : Config N (SequenceAverages.N0 S)), IsSmallMinimal S hG j hj Q.P.aV0 ε U →
      f (isometryConfig S r U) = f U)
    (hmin : ∀ hj : j ≤ S.k, ∀ ε > 0, ∃ δ : ℝ, 0 < δ ∧ ∀ (r : TorusIsometry S j)
      (U : Config N (SequenceAverages.N0 S)), IsSmallMinimal S hG j hj Q.P.aV0 δ U →
      IsSmallMinimal S hG j hj Q.P.aV0 ε (isometryConfig S r U)) :
    SumCovariant Q j α₀ α₁ E := by
  intro hj
  obtain ⟨ε₁, hε₁, hE⟩ := hE hj
  obtain ⟨ε₂, hε₂, hf⟩ := hf hj
  obtain ⟨δ, hδ, hmin⟩ := hmin hj ε₁ hε₁
  refine ⟨min (min ε₁ ε₂) δ, lt_min (lt_min hε₁ hε₂) hδ, fun r B hB hBε U hU _ _ ↦ ?_⟩
  have hs : IsSmallMinimal S hG j hj Q.P.aV0 (min (min ε₁ ε₂) δ) U := ⟨B, hB, hBε, hU⟩
  rw [hE _ (hmin r U (hs.mono (min_le_right _ _))), hE U (hs.mono ((min_le_left _ _).trans
    (min_le_left _ _))), hf r U (hs.mono ((min_le_left _ _).trans (min_le_right _ _)))]

end WilsonLoop

end CoreLean
