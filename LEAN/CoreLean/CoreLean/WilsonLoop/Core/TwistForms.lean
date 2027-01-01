module

public import CoreLean.WilsonLoop.Core.CellsOn
public import CoreLean.WilsonLoop.Core.ComplexGaugeTransformField
public import CoreLean.WilsonLoop.Core.HolderNeighbour
public import CoreLean.WilsonLoop.Core.PairSpaceGauge
public import CoreLean.WilsonLoop.Core.ProductForm
/-!
# The forms of the second entry under a complex gauge transformation

Core (`Continuum Limit Drafts/BALABAN_CORE.tex`) `lem:membership-twist`(ii), the condition (E4): for
a second entry `𝐉 = D^*_U K + D_U ψ + p` and `s = e^{iλ}` with values in `G^c`,
`Ad_s 𝐉 = D^*_U Ad_s K + D_U Ad_s ψ + Ad_s p + r` with the *same* gauge field `U`.  The
transformation `Ad_s` commutes with the transports of `U` up to the differences of `λ`; these give
the form `r`.

## Main definitions

* `SecondEntryForms.gaugeDefect a U u F`: the form
  `r = Ad_u (D^*_U K + D_U ψ) - D^*_U Ad_u K - D_U Ad_u ψ`.
* `SecondEntryForms.twist a U u F`: the forms `(Ad_u K, Ad_u ψ, Ad_u p + r)`.
* `IsFirstTwistOfSize S U X T i μ λ`: the bounds of `λ` and of its first differences, the part of
  `eq:twist-size` which the second entry reads.

## Main statements

* `HolderBoundOn.twist`: the Hölder bound of `Ad_s f`.
* `SecondEntryForms.IsFormOf.twist`: `F.twist` are forms of `Ad_s 𝐉`, with values in `𝔤^c`.
* `SecondEntryForms.IsOfSizeOn.pow_mul_norm_gaugeDefect_le`: `a_i³ ‖r‖ ≤ 64 μ γ`.
* `SecondEntryForms.IsOfSizeOn.twist`: the five numbers of `F.twist` are at most `(1 + 67 μ) γ`.

Each of the three estimates has a more general version `…_of_isFirstTwistOfSize`, which does not ask
for the bound of the second differences of `λ`.

## References

* Core `lem:membership-twist`(ii), `def:local-divergence-form`, `def:evaluation-pairs`(E4).
-/

@[expose] public section

open Finset Complex

open scoped Pointwise Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open Blocks Transports LatticePaths

variable {N : ℕ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

/-! ### The size of `λ` with its first differences -/

/-- **The size of a `0`-form with its first differences near a part `T` of a layer**: the first two
of the three bounds of Core `eq:twist-size` (`IsTwistOfSize`), of `‖λ(x)‖` at the sites of `X`
within `a_i` of a site of `T`, and of `a_i ‖(D_U λ)(b)‖` at the bonds of `X` which begin within
`a_i` and end within `max a_i 2a₀` of a site of `T`.  The second entry does not read the second
differences of `λ`. -/
structure IsFirstTwistOfSize (S : Scales) (U : Config N S.size) (X T : Finset (Site S.size))
    (i : ℕ) (μ : ℝ) (lam : Form0 N S.size) : Prop where
  /-- `‖λ(x)‖ ≤ μ`. -/
  norm_le : ∀ {x}, x ∈ X → (∃ y ∈ T, d1 y x ≤ S.L ^ i) → ‖lam x‖ ≤ μ
  /-- `a_i ‖(D_U λ)(b)‖ ≤ μ`. -/
  mul_norm_D0_le : ∀ {b : Fin 4 × Site S.size}, b ∈ bondsIn X → ∀ {y}, y ∈ T →
    d1 y b.2 ≤ S.L ^ i → d1 y (b.2 + unit _ b.1) ≤ max (S.L ^ i) 2 →
      S.spacing i * ‖D0 (S.spacing 0 : ℂ) U lam b.1 b.2‖ ≤ μ

section Size

variable {S : Scales} {U : Config N S.size} {X T : Finset (Site S.size)} {i : ℕ} {m : ℝ}
  {lam : Form0 N S.size}

/-- The bounds `eq:twist-size` contain those of the first differences. -/
theorem IsTwistOfSize.isFirstTwistOfSize (h : IsTwistOfSize S U X T i m lam) :
    IsFirstTwistOfSize S U X T i m lam :=
  ⟨h.norm_le, h.mul_norm_D0_le⟩

/-- `‖λ(x)‖ ≤ μ` at the sites of `T` in `X`. -/
theorem IsFirstTwistOfSize.norm_le_self (h : IsFirstTwistOfSize S U X T i m lam)
    {x : Site S.size} (hx : x ∈ X) (hxT : x ∈ T) : ‖lam x‖ ≤ m :=
  h.norm_le hx ⟨x, hxT, by simp [Transports.d1_self]⟩

end Size

/-! ### The Hölder bound -/

section Holder

variable {S : Scales} {G : GaugeGroup N} {U : Config N S.size} {X T : Finset (Site S.size)}
  {i : ℕ} {m : ℝ} {lam : Form0 N S.size}

/-- The change of `λ` along a shortest path in `X` from a site of `T`: at most `μ |x - x'|₁ / L^i`
for `|x - x'|₁ ≤ L^i`.  Only the bounds of `λ` and of its first differences enter. -/
theorem IsFirstTwistOfSize.norm_transport_sub_le (hlam : IsFirstTwistOfSize S U X T i m lam)
    (hU : LatticeKappa.IsGField G U) {x x' : Site S.size} (hx : x ∈ T) {γ : List (Bond S.size)}
    (hγ : IsShortest x x' γ) (hs : d1 x x' ≤ S.L ^ i) (hX : ∀ b ∈ γ, b.site ∈ X ∧ b.plus ∈ X) :
    ‖Ad (U.hol γ) (lam x') - lam x‖ ≤ m * ((d1 x x' : ℝ) / (S.L ^ i : ℕ)) := by
  have h0 := S.spacing_pos 0
  have hL : (0 : ℝ) < (S.L ^ i : ℕ) := by exact_mod_cast pow_pos S.L_pos i
  have hi : S.spacing i = (S.L ^ i : ℕ) * S.spacing 0 := by
    rw [S.spacing_eq_pow_mul]; push_cast; ring
  refine (norm_transport_sub_le_of_mem hU hγ hX (δ := m / (S.L ^ i : ℕ))
    fun b hb hd hd' ↦ ?_).trans_eq (by ring)
  have h := hlam.mul_norm_D0_le hb hx (hd.trans hs) (hd'.trans (hs.trans (le_max_left _ _)))
  rw [Ad_sub_eq_smul_Dfw h0.ne', norm_smul, norm_real, Real.norm_of_nonneg h0.le,
    le_div_iff₀ hL]
  rw [hi, D0] at h
  linarith

/-- The change of `λ` along a shortest path in `X` from a site of `T`: at most `μ |x - x'|₁ / L^i`
for `|x - x'|₁ ≤ L^i`. -/
theorem IsTwistOfSize.norm_transport_sub_le (hlam : IsTwistOfSize S U X T i m lam)
    (hU : LatticeKappa.IsGField G U) {x x' : Site S.size} (hx : x ∈ T) {γ : List (Bond S.size)}
    (hγ : IsShortest x x' γ) (hs : d1 x x' ≤ S.L ^ i) (hX : ∀ b ∈ γ, b.site ∈ X ∧ b.plus ∈ X) :
    ‖Ad (U.hol γ) (lam x') - lam x‖ ≤ m * ((d1 x x' : ℝ) / (S.L ^ i : ℕ)) :=
  hlam.isFirstTwistOfSize.norm_transport_sub_le hU hx hγ hs hX

/-- **The Hölder bound of `Ad_s f`** (Core, the proof of `lem:membership-twist`(ii)): with the
transports of the same gauge field `U`, the constant grows by the factor `1 + 19 μ`, for an exponent
`0 ≤ β ≤ 1` and a function `f` whose values on `T` are at most the constant.  Only the
bounds of `λ` and of its first differences enter. -/
theorem HolderBoundOn.twist_of_isFirstTwistOfSize [NeZero N] {ι : Type*}
    {cell : ι → Set (Fin 4 → ℤ)} {f : ι → Form0 N S.size} {c β : ℝ}
    (h : HolderBoundOn U X T (S.L ^ i) cell f c β)
    (hU : LatticeKappa.IsGField G U) (hi : i ≤ S.k) (hβ0 : 0 ≤ β) (hβ : β ≤ 1) (hm : m ≤ 1 / 128)
    (hlam : IsFirstTwistOfSize S U X T i m lam) (hcell : ∀ l, (0 : Fin 4 → ℤ) ∈ cell l)
    (hf : ∀ l, ∀ x ∈ T, (∀ z ∈ cell l, ofs x z ∈ X) → ‖f l x‖ ≤ c) :
    HolderBoundOn U X T (S.L ^ i) cell (fun l ↦ AdF0 (fun x ↦ expU (I • lam x)) (f l))
      ((1 + 19 * m) * c) β := by
  intro l x x' γ hx hx' hγ h0 hs hX
  have hpath := hγ.mem_of_forall_boxHull (by linarith [S.four_mul_pow_lt_size hi])
    (Or.inl (hcell l)) (Or.inr ⟨0, hcell l, by simp⟩) hX
  have hxX : x ∈ X := by
    simpa only [LatticePaths.ofs_zero] using hX 0 (subset_boxHull _ (Or.inl (hcell l)))
  have hfx := hf l x hx fun z hz ↦ hX z (subset_boxHull _ (Or.inl hz))
  have hc : 0 ≤ c := (norm_nonneg _).trans hfx
  have hW : U.hol γ ∈ G.carrier := hU.hol_mem γ
  have hlx := hlam.norm_le_self hxX hx
  have hlx' := hlam.norm_le hx' ⟨x, hx, hs⟩
  have hm0 := (norm_nonneg _).trans hlx
  set t : ℝ := (d1 x x' : ℝ) / (S.L ^ i : ℕ)
  have ht0 : 0 ≤ t := by positivity
  have ht1 : t ≤ 1 := div_le_one_of_le₀ (by exact_mod_cast hs) (by positivity)
  have ht : t ≤ t ^ β := Real.self_le_rpow_of_le_one ht0 ht1 hβ
  have ht1' : t ^ β ≤ 1 := Real.rpow_le_one ht0 ht1 hβ0
  have h1 := norm_Ad_expU_comm_le hW (hlx.trans (by linarith)) (hlx'.trans (by linarith)) (f l x')
  have h2 := norm_Ad_expU_le (hlx.trans (by linarith)) (Ad (U.hol γ) (f l x') - f l x)
  have h3 := h l x x' γ hx hx' hγ h0 hs hX
  have h4 := hlam.norm_transport_sub_le hU hx hγ hs hpath
  have h5 : ‖f l x'‖ ≤ 2 * c := by
    have := norm_le_insert' (Ad (U.hol γ) (f l x')) (f l x)
    rw [GaugeGroup.opNorm_Ad hW] at this
    linarith [mul_le_of_le_one_right hc ht1']
  have e : Ad (U.hol γ) (Ad (expU (I • lam x')) (f l x')) - Ad (expU (I • lam x)) (f l x) =
      Ad (expU (I • lam x)) (Ad (U.hol γ) (f l x') - f l x) -
        (Ad (expU (I • lam x)) (Ad (U.hol γ) (f l x')) -
          Ad (U.hol γ) (Ad (expU (I • lam x')) (f l x'))) := by
    rw [Ad_sub]
    abel
  simp only [AdF0]
  rw [e]
  calc _ ≤ (1 + 3 * m) * (c * t ^ β) + 8 * (m * t) * (2 * c) :=
        (norm_sub_le _ _).trans (add_le_add (h2.trans (by gcongr)) (h1.trans (by gcongr)))
    _ ≤ (1 + 3 * m) * (c * t ^ β) + 8 * (m * t ^ β) * (2 * c) := by gcongr
    _ = (1 + 19 * m) * c * t ^ β := by ring

/-- **The Hölder bound of `Ad_s f`** (Core, the proof of `lem:membership-twist`(ii)): with the
transports of the same gauge field `U`, the constant grows by the factor `1 + 19 μ`, for an exponent
`0 ≤ β ≤ 1` and a function `f` whose values on `T` are at most the constant. -/
theorem HolderBoundOn.twist [NeZero N] {ι : Type*} {cell : ι → Set (Fin 4 → ℤ)}
    {f : ι → Form0 N S.size} {c β : ℝ} (h : HolderBoundOn U X T (S.L ^ i) cell f c β)
    (hU : LatticeKappa.IsGField G U) (hi : i ≤ S.k) (hβ0 : 0 ≤ β) (hβ : β ≤ 1) (hm : m ≤ 1 / 128)
    (hlam : IsTwistOfSize S U X T i m lam) (hcell : ∀ l, (0 : Fin 4 → ℤ) ∈ cell l)
    (hf : ∀ l, ∀ x ∈ T, (∀ z ∈ cell l, ofs x z ∈ X) → ‖f l x‖ ≤ c) :
    HolderBoundOn U X T (S.L ^ i) cell (fun l ↦ AdF0 (fun x ↦ expU (I • lam x)) (f l))
      ((1 + 19 * m) * c) β :=
  h.twist_of_isFirstTwistOfSize hU hi hβ0 hβ hm hlam.isFirstTwistOfSize hcell hf

end Holder

/-! ### The forms -/

namespace SecondEntryForms

section Defect

variable {n : ℕ}

/-- **The form `r` of the transform of a second entry** (Core, the proof of
`lem:membership-twist`(ii)): `r = Ad_u (D^*_U K + D_U ψ) - D^*_U Ad_u K - D_U Ad_u ψ`, the defect of
the covariance of the divergence form under a transformation of the forms alone. -/
def gaugeDefect (a : ℂ) (U : Config N n) (u : Site n → GLN) (F : SecondEntryForms N n) :
    Form1 N n :=
  AdF1 u (Ds2 a U F.K + D0 a U F.ψ) - (Ds2 a U (AdF2 u F.K) + D0 a U (AdF0 u F.ψ))

/-- **The forms of the transform of a second entry, with the same gauge field** (Core
`lem:membership-twist`(ii)): `Ad_u K`, `Ad_u ψ` and `Ad_u p + r`. -/
def twist (a : ℂ) (U : Config N n) (u : Site n → GLN) (F : SecondEntryForms N n) :
    SecondEntryForms N n :=
  F.gauge u + ofP (F.gaugeDefect a U u)

variable (a : ℂ) (U : Config N n) (u : Site n → (Matrix (Fin N) (Fin N) ℂ)ˣ)
  (F : SecondEntryForms N n)

@[simp] theorem twist_K : (F.twist a U u).K = AdF2 u F.K := by simp [twist]

@[simp] theorem twist_ψ : (F.twist a U u).ψ = AdF0 u F.ψ := by simp [twist]

@[simp] theorem twist_p : (F.twist a U u).p = AdF1 u F.p + F.gaugeDefect a U u := by simp [twist]

/-- The form `r` is the sum of the commutators of `Ad_u` with the transports of `U` from the
neighbours of the site. -/
theorem gaugeDefect_apply (μ : Fin 4) (x : Site n) :
    F.gaugeDefect a U u μ x =
      (∑ ν, if ν ≠ μ then a⁻¹ •
          (Ad (u x) (Ad (U.val ⟨x, ν, false⟩) (F.K ν μ (x - unit n ν))) -
            Ad (U.val ⟨x, ν, false⟩) (Ad (u (x - unit n ν)) (F.K ν μ (x - unit n ν)))) else 0) +
        a⁻¹ • (Ad (u x) (Ad (U μ x) (F.ψ (x + unit n μ))) -
          Ad (U μ x) (Ad (u (x + unit n μ)) (F.ψ (x + unit n μ)))) := by
  have e : F.gaugeDefect a U u μ x =
      (Ad (u x) (Ds2 a U F.K μ x) - Ds2 a U (AdF2 u F.K) μ x) +
        (Ad (u x) (D0 a U F.ψ μ x) - D0 a U (AdF0 u F.ψ) μ x) := by
    simp only [gaugeDefect, Pi.sub_apply, Pi.add_apply, AdF1, Ad_add]
    abel
  rw [e, Ds2, Ds2, Ad_sum, ← sum_sub_distrib]
  refine congrArg₂ _ (sum_congr rfl fun ν _ ↦ ?_) ?_
  · split_ifs
    · simp only [Dbw, AdF2, Ad_smul, Ad_sub, ← smul_sub]
      congr 1
      abel
    · simp [Ad]
  · simp only [D0, Dfw, AdF0, Ad_smul, Ad_sub, ← smul_sub]
    congr 1
    abel

end Defect

section Forms

variable {n : ℕ} [NeZero n] {G : GaugeGroup N} {F : SecondEntryForms N n} {a : ℂ}
  {U : Config N n} {X : Finset (Site n)} {lam : Form0 N n}

/-- **The transformed forms are forms of the transformed second entry** (Core
`lem:membership-twist`(ii)): `Ad_s 𝐉 = D^*_U Ad_s K + D_U Ad_s ψ + (Ad_s p + r)` at the interior
bonds of `X`, with the same gauge field `U`, for `s = e^{iλ}` with `λ` in `𝔤^c`. -/
theorem IsFormOf.twist (hG : G.LieInput) {J : bondsIn X → Mat} (h : F.IsFormOf G a U X J)
    (hU : LatticeKappa.IsGField G U) (hlam : ∀ x ∈ X, lam x ∈ G.lieC) :
    (F.twist a U fun x ↦ expU (I • lam x)).IsFormOf G a U X
      fun b ↦ Ad (expU (I • lam b.1.2)) (J b) := by
  have mem {x : Site n} (hx : x ∈ X) {Z : Mat} (hZ : Z ∈ G.lieC) :
      Ad (expU (I • lam x)) Z ∈ G.lieC := GaugeGroup.Ad_expU_mem hG (hlam x hx) hZ
  have sm (c : ℂ) {Z : Mat} (hZ : Z ∈ G.lieC) : c • Z ∈ G.lieC :=
    (GaugeGroup.lieCSubmodule hG).smul_mem c hZ
  have sb {Y Z : Mat} (hY : Y ∈ G.lieC) (hZ : Z ∈ G.lieC) : Y - Z ∈ G.lieC :=
    (GaugeGroup.lieCSubmodule hG).sub_mem hY hZ
  have ad {Y Z : Mat} (hY : Y ∈ G.lieC) (hZ : Z ∈ G.lieC) : Y + Z ∈ G.lieC :=
    (GaugeGroup.lieCSubmodule hG).add_mem hY hZ
  refine ⟨fun x μ ν hp ↦ ?_, fun x μ ν hp ↦ ?_, fun x hx ↦ ?_, fun b hb ↦ ?_, fun b hb ↦ ?_⟩
  · rw [twist_K]
    exact mem (plaqCorners_subset_iff.1 hp).1 (h.K_mem x μ ν hp)
  · rw [twist_K, AdF2, AdF2, h.K_antisymm x μ ν hp, Ad_neg]
  · rw [twist_ψ]
    exact mem hx (h.ψ_mem x hx)
  · obtain ⟨hx, hxμ⟩ := mem_bondsIn.1 (innerBondsIn_subset_bondsIn X hb)
    rw [twist_p, Pi.add_apply, Pi.add_apply, gaugeDefect_apply]
    refine ad (mem hx (h.p_mem b hb)) (ad ((GaugeGroup.lieCSubmodule hG).sum_mem fun ν _ ↦ ?_) ?_)
    · split_ifs with hν
      · have hp := (mem_innerBondsIn.1 hb ν hν).2
        have hK := h.K_mem _ _ _ hp
        have hW := hU.val_mem ⟨b.2, ν, false⟩
        exact sm _ (sb (mem hx (GaugeGroup.Ad_mem_lieC_of_mem hW hK))
          (GaugeGroup.Ad_mem_lieC_of_mem hW (mem (plaqCorners_subset_iff.1 hp).1 hK)))
      · exact (GaugeGroup.lieCSubmodule hG).zero_mem
    · exact sm _ (sb (mem hx (GaugeGroup.Ad_mem_lieC_of_mem (hU _ _) (h.ψ_mem _ hxμ)))
        (GaugeGroup.Ad_mem_lieC_of_mem (hU _ _) (mem hxμ (h.ψ_mem _ hxμ))))
  · rw [h.eq b hb, twist_K, twist_ψ, twist_p]
    simp only [gaugeDefect, Pi.add_apply, Pi.sub_apply, AdF1, Ad_add]
    abel

end Forms

section Size

variable [NeZero N] {S : Scales} {G : GaugeGroup N} {F : SecondEntryForms N S.size}
  {U : Config N S.size} {X T : Finset (Site S.size)} {i : ℕ} {β γ m : ℝ} {lam : Form0 N S.size}

omit [NeZero N] in
/-- The size of forms on a set with a site of `X` is nonnegative. -/
theorem IsOfSizeOn.nonneg (h : F.IsOfSizeOn U X T i β γ) {x : Site S.size} (hx : x ∈ T)
    (hxX : x ∈ X) : 0 ≤ γ :=
  (by positivity : (0 : ℝ) ≤ S.spacing i ^ 2 * ‖F.ψ x‖).trans (h.ψ_le x hx hxX)

/-- **The form `r` is small** (Core `lem:membership-twist`(ii)): `a_i³ ‖r‖ ≤ 64 μ γ` at the interior
bonds of `X` which begin in `T`; the Core has `36 μ γ` with a smaller bound of the transformations,
and states `2¹⁴ μ γ`.  Only the bounds of `λ` and of its first differences enter. -/
theorem IsOfSizeOn.pow_mul_norm_gaugeDefect_le_of_isFirstTwistOfSize (h : F.IsOfSizeOn U X T i β γ)
    (hU : LatticeKappa.IsGField G U) (hβ : 0 ≤ β) (hm : m ≤ 1 / 128)
    (hlam : IsFirstTwistOfSize S U X T i m lam) {b : Fin 4 × Site S.size} (hb : b ∈ innerBondsIn X)
    (hbT : b.2 ∈ T) :
    S.spacing i ^ 3 * ‖F.gaugeDefect (S.spacing 0 : ℂ) U (fun x ↦ expU (I • lam x)) b.1 b.2‖ ≤
      64 * m * γ := by
  have h0 := S.spacing_pos 0
  have hi := S.spacing_pos i
  have hbX := innerBondsIn_subset_bondsIn X hb
  obtain ⟨hx, hxμ⟩ := mem_bondsIn.1 hbX
  have hL : 1 ≤ S.L ^ i := Nat.one_le_pow _ _ S.L_pos
  have hlx := hlam.norm_le_self hx hbT
  have hm0 := (norm_nonneg _).trans hlx
  -- one commutator, with the factor `a₀⁻¹`
  have key {W : GLN} (hW : W ∈ G.carrier) {y : Site S.size} (hy : y ∈ X) (hyd : d1 b.2 y ≤ 1)
      (hd : S.spacing i * ‖Ad W (lam y) - lam b.2‖ ≤ S.spacing 0 * m) {Z : Mat}
      (hZ : S.spacing i ^ 2 * ‖Z‖ ≤ 2 * γ) :
      S.spacing i ^ 3 * ‖(S.spacing 0 : ℂ)⁻¹ • (Ad (expU (I • lam b.2)) (Ad W Z) -
        Ad W (Ad (expU (I • lam y)) Z))‖ ≤ 16 * m * γ := by
    have h1 := norm_Ad_expU_comm_le hW (hlx.trans (by linarith))
      ((hlam.norm_le hy ⟨b.2, hbT, hyd.trans hL⟩).trans (by linarith)) Z
    rw [norm_smul, norm_inv, norm_real, Real.norm_of_nonneg h0.le, ← mul_assoc,
      mul_comm _ (S.spacing 0)⁻¹, mul_assoc, inv_mul_le_iff₀ h0]
    calc _ ≤ S.spacing i ^ 3 * (8 * ‖Ad W (lam y) - lam b.2‖ * ‖Z‖) := by gcongr
      _ = 8 * (S.spacing i * ‖Ad W (lam y) - lam b.2‖) * (S.spacing i ^ 2 * ‖Z‖) := by ring
      _ ≤ 8 * (S.spacing 0 * m) * (2 * γ) := by gcongr
      _ = _ := by ring
  have diff {κ : Fin 4} {y : Site S.size} (hy : (κ, y) ∈ bondsIn X) (hyd : d1 b.2 y ≤ 1)
      (hyd' : d1 b.2 (y + unit _ κ) ≤ 1) :
      S.spacing i * ‖Ad (U κ y) (lam (y + unit _ κ)) - lam y‖ ≤ S.spacing 0 * m := by
    have := mul_le_mul_of_nonneg_left (hlam.mul_norm_D0_le hy hbT (hyd.trans hL)
      (hyd'.trans (one_le_two.trans (le_max_right _ _)))) h0.le
    rw [Ad_sub_eq_smul_Dfw h0.ne', norm_smul, norm_real, Real.norm_of_nonneg h0.le]
    rw [D0] at this
    linarith
  have hψ := key (hU b.1 b.2) hxμ (WalkLocal.d1_add_unit_le _ _)
    (diff hbX (by simp [d1_self]) (WalkLocal.d1_add_unit_le _ _))
    (h.sq_mul_norm_ψ_add_unit_le hU hβ hbX hbT)
  have hK (ν : Fin 4) (hν : ν ≠ b.1) := key (hU.val_mem ⟨b.2, ν, false⟩)
    (y := b.2 - unit _ ν) (plaqCorners_subset_iff.1 (mem_innerBondsIn.1 hb ν hν).2).1
    (WalkLocal.d1_sub_unit_le _ _) (by
      have hd := diff (κ := ν) (y := b.2 - unit _ ν)
        (mem_bondsIn.2 ⟨(plaqCorners_subset_iff.1 (mem_innerBondsIn.1 hb ν hν).2).1,
          by simpa using hx⟩) (WalkLocal.d1_sub_unit_le _ _) (by simp [d1_self])
      rw [sub_add_cancel] at hd
      have e : Ad (U.val ⟨b.2, ν, false⟩) (lam (b.2 - unit _ ν)) - lam b.2 =
          -Ad (U ν (b.2 - unit _ ν))⁻¹
            (Ad (U ν (b.2 - unit _ ν)) (lam b.2) - lam (b.2 - unit _ ν)) := by
        simp [Config.val, Ad_sub, ← Ad_mul, Ad_one]
      rwa [e, norm_neg, G.opNorm_Ad (G.carrier.inv_mem (hU _ _))])
    (h.sq_mul_norm_K_sub_unit_le hU hβ hb hbT hν)
  have h3 : (0 : ℝ) ≤ S.spacing i ^ 3 := by positivity
  rw [gaugeDefect_apply]
  calc _ ≤ S.spacing i ^ 3 * ∑ ν, ‖_‖ + 16 * m * γ := by
        refine (mul_le_mul_of_nonneg_left (norm_add_le _ _) h3).trans ?_
        rw [mul_add]
        exact add_le_add (mul_le_mul_of_nonneg_left (norm_sum_le _ _) h3) hψ
    _ ≤ (∑ ν : Fin 4, if ν ≠ b.1 then 16 * m * γ else 0) + 16 * m * γ := by
        rw [mul_sum]
        gcongr with ν
        split_ifs with hν
        · exact hK ν hν
        · simp
    _ = 64 * m * γ := by
        rw [← sum_filter, sum_const, filter_ne' univ b.1, card_erase_of_mem (mem_univ _), card_univ,
          Fintype.card_fin, nsmul_eq_mul]
        push_cast
        ring

/-- **The form `r` is small** (Core `lem:membership-twist`(ii)): `a_i³ ‖r‖ ≤ 64 μ γ` at the interior
bonds of `X` which begin in `T`; the Core has `36 μ γ` with a smaller bound of the transformations,
and states `2¹⁴ μ γ`. -/
theorem IsOfSizeOn.pow_mul_norm_gaugeDefect_le (h : F.IsOfSizeOn U X T i β γ)
    (hU : LatticeKappa.IsGField G U) (hβ : 0 ≤ β) (hm : m ≤ 1 / 128)
    (hlam : IsTwistOfSize S U X T i m lam) {b : Fin 4 × Site S.size} (hb : b ∈ innerBondsIn X)
    (hbT : b.2 ∈ T) :
    S.spacing i ^ 3 * ‖F.gaugeDefect (S.spacing 0 : ℂ) U (fun x ↦ expU (I • lam x)) b.1 b.2‖ ≤
      64 * m * γ :=
  h.pow_mul_norm_gaugeDefect_le_of_isFirstTwistOfSize hU hβ hm hlam.isFirstTwistOfSize hb hbT

/-- **The size of the transformed forms** (Core `lem:membership-twist`(ii), the condition (E4)):
with the same gauge field, the five numbers grow by the factor `1 + 67 μ`; the Core states
`1 + 2¹⁴ μ`.  Only the bounds of `λ` and of its first differences enter. -/
theorem IsOfSizeOn.twist_of_isFirstTwistOfSize (h : F.IsOfSizeOn U X T i β γ)
    (hU : LatticeKappa.IsGField G U) (hTX : T ⊆ X) (hi : i ≤ S.k) (hβ : 0 ≤ β) (hβ' : β ≤ 1)
    (hm : m ≤ 1 / 128)
    (hlam : IsFirstTwistOfSize S U X T i m lam) :
    (F.twist (S.spacing 0 : ℂ) U fun x ↦ expU (I • lam x)).IsOfSizeOn U X T i β
      ((1 + 67 * m) * γ) := by
  refine .of_forall_mem fun x₀ hx₀ ↦ ⟨T, hx₀, ?_⟩
  have near {x : Site S.size} (hx : x ∈ T) : ‖lam x‖ ≤ m :=
    hlam.norm_le_self (hTX hx) hx
  have hm0 : 0 ≤ m := (norm_nonneg _).trans (near hx₀)
  have hγ : 0 ≤ γ := h.nonneg hx₀ (hTX hx₀)
  have h2 : 0 < S.spacing i ^ 2 := pow_pos (S.spacing_pos i) 2
  have hmγ : 0 ≤ m * γ := mul_nonneg hm0 hγ
  -- the suprema
  have sup {x : Site S.size} (hx : x ∈ T) {c : ℝ} (hc : 0 ≤ c) {Z : Mat} (hZ : c * ‖Z‖ ≤ γ) :
      c * ‖Ad (expU (I • lam x)) Z‖ ≤ (1 + 3 * m) * γ :=
    calc _ ≤ c * ((1 + 3 * m) * ‖Z‖) := by
          refine mul_le_mul_of_nonneg_left
            ((norm_Ad_expU_le ((near hx).trans (by linarith)) Z).trans ?_) hc
          gcongr
          exact near hx
      _ = (1 + 3 * m) * (c * ‖Z‖) := by ring
      _ ≤ _ := by gcongr
  have hc : (1 + 19 * m) * (γ / S.spacing i ^ 2) ≤ (1 + 67 * m) * γ / S.spacing i ^ 2 := by
    rw [mul_div_assoc']
    gcongr
    norm_num
  refine ⟨fun x hx μ ν hp ↦ ?_, ?_, fun x hx hX ↦ ?_, ?_, fun b hb hT ↦ ?_⟩
  · rw [twist_K]
    exact (sup hx h2.le (h.K_le x hx μ ν hp)).trans (by linarith)
  · simp only [twist_K]
    exact (h.K_holder.twist_of_isFirstTwistOfSize hU hi hβ hβ' hm hlam
      (fun l ↦ zero_mem_plaqCell l.1 l.2) fun l x hx hX ↦ (le_div_iff₀' h2).2
        (h.K_le x hx l.1 l.2 (plaqCorners_subset_of_plaqCell hX))).mono_const hc
  · rw [twist_ψ]
    exact (sup hx h2.le (h.ψ_le x hx hX)).trans (by linarith)
  · simp only [twist_ψ]
    exact (h.ψ_holder.twist_of_isFirstTwistOfSize hU hi hβ hβ' hm hlam (fun _ ↦ zero_mem_siteCell)
      fun _ x hx _ ↦ (le_div_iff₀' h2).2 (h.ψ_le x hx (hTX hx))).mono_const hc
  · rw [twist_p, Pi.add_apply, Pi.add_apply]
    have h3 : (0 : ℝ) ≤ S.spacing i ^ 3 := (pow_pos (S.spacing_pos i) 3).le
    refine (mul_le_mul_of_nonneg_left (norm_add_le _ _) h3).trans ?_
    rw [mul_add]
    have h4 := sup hT h3 (h.p_le b hb hT)
    have h5 := h.pow_mul_norm_gaugeDefect_le_of_isFirstTwistOfSize hU hβ hm hlam hb hT
    rw [AdF1]
    linarith

/-- **The size of the transformed forms** (Core `lem:membership-twist`(ii), the condition (E4)):
with the same gauge field, the five numbers grow by the factor `1 + 67 μ`; the Core states
`1 + 2¹⁴ μ`. -/
theorem IsOfSizeOn.twist (h : F.IsOfSizeOn U X T i β γ) (hU : LatticeKappa.IsGField G U)
    (hTX : T ⊆ X) (hi : i ≤ S.k) (hβ : 0 ≤ β) (hβ' : β ≤ 1) (hm : m ≤ 1 / 128)
    (hlam : IsTwistOfSize S U X T i m lam) :
    (F.twist (S.spacing 0 : ℂ) U fun x ↦ expU (I • lam x)).IsOfSizeOn U X T i β
      ((1 + 67 * m) * γ) :=
  h.twist_of_isFirstTwistOfSize hU hTX hi hβ hβ' hm hlam.isFirstTwistOfSize

end Size

end SecondEntryForms

end CoreLean.WilsonLoop
