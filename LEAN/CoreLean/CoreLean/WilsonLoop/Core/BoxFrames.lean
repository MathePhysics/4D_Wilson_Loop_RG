module

public import CoreLean.WilsonLoop.Core.BoxFrameField
public import CoreLean.WilsonLoop.Core.ChainFirstLink

/-!
# Gauges of the reference field in the boxes

Core (`Continuum Limit Drafts/BALABAN_CORE.tex`), `prop:second-configuration`, the hypothesis (b)
and "The gauge of the base in a box".  In a box `Λ_X` the reference field `U` is near `1` in a
gauge: `U^{v_X} = e^{ia₀A_X}` with a form `A_X` which is small with its first differences.  The
hypothesis concerns the bonds of `Λ_X` only.  The gauges are normalised at one point of each box by
a constant element of the group, and continued by `1` to one function `v` on all the sites.

## Main definitions

* `IsInnerSite`: the bonds from a site and from its neighbours lie in a set.
* `IsBoxFrame`: the hypothesis (b) for a set `Λ`, a gauge `v` and a form `A`.

## Main statements

* `IsBoxFrame.const_mul`: the frame `(g v, Ad_g A)` for a constant `g` of the group.
* `IsBoxFrame.gauge_frameForm`: `W₃^v = e^{ia₀𝔞}` on the bonds of the box, with the bound of `𝔞`.
* `Label.AreSmallOld.exists_boxFrames`: the gauges of the boxes as one function with prescribed
  values at one point of each box.

## References

* Core, `prop:second-configuration` (b) and the proof, `eq:box-frame-field`, `lem:box-gauge`.
-/

@[expose] public section

open Finset

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open AverageHolo Blocks LatticeKappa LatticePaths Transports

variable {N : ℕ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

/-- **The bonds which the first differences at `x` read lie in `Λ`**: those which leave `x` and
those which leave its neighbours `x + e_μ`. -/
def IsInnerSite {m : ℕ} [NeZero m] (Λ : Finset (Site m)) (x : Site m) : Prop :=
  ∀ ν, (ν, x) ∈ bondsIn Λ ∧ ∀ μ, (ν, x + unit m μ) ∈ bondsIn Λ

/-- An inner site of a set is one of every larger set. -/
theorem IsInnerSite.mono {m : ℕ} [NeZero m] {Λ Λ' : Finset (Site m)} {x : Site m}
    (h : IsInnerSite Λ' x) (hΛ : Λ' ⊆ Λ) : IsInnerSite Λ x := fun ν ↦
  ⟨bondsIn_mono hΛ (h ν).1, fun μ ↦ bondsIn_mono hΛ ((h ν).2 μ)⟩

variable {S : Scales} {G : GaugeGroup N} {n : ℕ} {β t : ℝ} {Λ : Finset (Site S.size)}
  {U : Config N S.size} {v : Site S.size → (Matrix (Fin N) (Fin N) ℂ)ˣ} {A : Form1 N S.size}

section Congr

variable {A' : Form1 N S.size} (hA : ∀ b ∈ bondsIn Λ, A' b.1 b.2 = A b.1 b.2) {x z : Site S.size}
include hA

private theorem gradU_congr_of_isInnerSite (hx : IsInnerSite Λ x) (i : Fin 4 × Fin 4) :
    gradU (S.spacing 0 : ℂ) U A' i x = gradU (S.spacing 0 : ℂ) U A i x := by
  simp only [gradU, Dfw]
  rw [hA _ (hx i.2).1, hA _ ((hx i.2).2 i.1)]

/-- `N(A; x)` reads the form `A` in `Λ` at an inner site `x`. -/
theorem unitNorm_congr_of_isInnerSite (hx : IsInnerSite Λ x) (a : ℝ) :
    unitNorm U A' a x = unitNorm U A a x := by
  simp only [unitNorm, gradU_congr_of_isInnerSite hA hx]
  rw [show (fun μ ↦ A' μ x) = fun μ ↦ A μ x from funext fun μ ↦ hA (μ, x) (hx μ).1]

/-- The increment of the first differences reads the form in `Λ` at inner sites. -/
theorem gradIncrement_congr_of_isInnerSite (hx : IsInnerSite Λ x) (hz : IsInnerSite Λ z)
    (γ : List (Bond S.size)) : gradIncrement U A' x z γ = gradIncrement U A x z γ := by
  simp only [gradIncrement, gradU_congr_of_isInnerSite hA hx, gradU_congr_of_isInnerSite hA hz]

end Congr

/-- **A gauge of a box in which the field is small** (Core, `prop:second-configuration`(b)), for the
field `U` in the box `Λ`, in the unit `a_n`: `v` has its values in `G`, `U^v = e^{ia₀A}` on the
bonds of `Λ` with a form `A` with values in `𝔤`, `a_n‖A‖` and `a_n‖A‖ + a_n²‖∇A‖` are at most `t`,
and `a_n²‖(∇A)(z) - (∇A)(x)‖ ≤ t (|z - x|₁ / a_n)^β` for `|z - x|₁ ≤ a_n`, where the first
differences are those of the trivial gauge field and are read in `Λ`. -/
structure IsBoxFrame (S : Scales) (G : GaugeGroup N) (n : ℕ) (β t : ℝ) (Λ : Finset (Site S.size))
    (U : Config N S.size) (v : Site S.size → GLN) (A : Form1 N S.size) : Prop where
  gauge_mem : ∀ x ∈ Λ, v x ∈ G.carrier
  form_mem : ∀ b ∈ bondsIn Λ, A b.1 b.2 ∈ G.lie
  gauge_eq : ∀ b ∈ bondsIn Λ,
    U.gauge v b.1 b.2 = expU ((Complex.I * (S.spacing 0 : ℂ)) • A b.1 b.2)
  norm_le : ∀ b ∈ bondsIn Λ, S.spacing n * ‖A b.1 b.2‖ ≤ t
  unitNorm_le : ∀ x, IsInnerSite Λ x → unitNorm 1 A (S.spacing n) x ≤ t
  gradIncrement_le : ∀ x z γ, IsInnerSite Λ x → IsInnerSite Λ z → IsShortest x z γ →
    d1 x z ≤ S.L ^ n →
      S.spacing n ^ 2 * gradIncrement 1 A x z γ ≤ t * ((d1 x z : ℝ) / S.L ^ n) ^ β

namespace IsBoxFrame

/-- A frame of a set is one of every smaller set. -/
theorem mono (h : IsBoxFrame S G n β t Λ U v A) {Λ' : Finset (Site S.size)} (hΛ : Λ' ⊆ Λ) :
    IsBoxFrame S G n β t Λ' U v A :=
  ⟨fun x hx ↦ h.gauge_mem x (hΛ hx), fun b hb ↦ h.form_mem b (bondsIn_mono hΛ hb),
    fun b hb ↦ h.gauge_eq b (bondsIn_mono hΛ hb), fun b hb ↦ h.norm_le b (bondsIn_mono hΛ hb),
    fun x hx ↦ h.unitNorm_le x (hx.mono hΛ),
    fun x z γ hx hz ↦ h.gradIncrement_le x z γ (hx.mono hΛ) (hz.mono hΛ)⟩

/-- A frame reads the field on the bonds of the set only. -/
theorem congr_field (h : IsBoxFrame S G n β t Λ U v A) {U' : Config N S.size}
    (hU : EqOnBondsIn Λ U U') : IsBoxFrame S G n β t Λ U' v A :=
  { h with
    gauge_eq := fun b hb ↦ by
      rw [← h.gauge_eq b hb, Config.gauge, Config.gauge, hU b hb] }

/-- A constant element of the group changes the frame (Core, the proof of
`prop:second-configuration`: `v = h₀₃(y_X)v_X(y_X)⁻¹ v_X`). -/
theorem const_mul (h : IsBoxFrame S G n β t Λ U v A) {g : GLN} (hg : g ∈ G.carrier) :
    IsBoxFrame S G n β t Λ U (fun x ↦ g * v x) (AdF1 (fun _ ↦ g) A) := by
  have hu : (g : Mat) ∈ Matrix.unitaryGroup (Fin N) ℂ := G.unitary _ hg
  have h1 : (1 : Config N S.size) = (1 : Config N S.size).gauge fun _ ↦ g := by
    funext μ x
    simp [Config.gauge]
  refine ⟨fun x hx ↦ mul_mem hg (h.gauge_mem x hx), fun b hb ↦ G.Ad_mem_lie hg (h.form_mem b hb),
    fun b hb ↦ ?_, fun b hb ↦ ?_, fun x hx ↦ ?_, fun x z γ hx hz hγ hd ↦ ?_⟩
  · rw [AdF1, ← Ad_smul, ← expU_conj, ← h.gauge_eq b hb]
    simp only [Config.gauge]
    group
  · rw [AdF1, G.opNorm_Ad hg]
    exact h.norm_le b hb
  · rw [h1, unitNorm_gauge _ hu]
    exact h.unitNorm_le x hx
  · rw [h1, gradIncrement_gauge hu hγ]
    exact h.gradIncrement_le x z γ hx hz hγ hd

/-- The frame is read in the box only. -/
theorem congr (h : IsBoxFrame S G n β t Λ U v A) {v' : Site S.size → GLN} {A' : Form1 N S.size}
    (hv : ∀ x ∈ Λ, v' x = v x) (hA : ∀ b ∈ bondsIn Λ, A' b.1 b.2 = A b.1 b.2) :
    IsBoxFrame S G n β t Λ U v' A' := by
  refine ⟨fun x hx ↦ hv x hx ▸ h.gauge_mem x hx, fun b hb ↦ hA b hb ▸ h.form_mem b hb,
    fun b hb ↦ ?_, fun b hb ↦ hA b hb ▸ h.norm_le b hb,
    fun x hx ↦ (unitNorm_congr_of_isInnerSite hA hx _).trans_le (h.unitNorm_le x hx),
    fun x z γ hx hz hγ hd ↦ ?_⟩
  · rw [hA b hb, ← h.gauge_eq b hb, Config.gauge, Config.gauge, hv _ (mem_bondsIn.1 hb).1,
      hv _ (mem_bondsIn.1 hb).2]
  · rw [gradIncrement_congr_of_isInnerSite hA hx hz]
    exact h.gradIncrement_le x z γ hx hz hγ hd

variable [NeZero N] {Y B : Form1 N S.size} {p q : ℝ}

/-- **The field in a box** (Core, the proof of `prop:second-configuration`, "The gauge of the base
in a box"): `(e^{ia₀Y}e^{ia₀B}U)^v = e^{ia₀𝔞}` on the bonds of the box, for the form `𝔞` of
`frameForm`, which has its values in `𝔤^c` and satisfies `a_n‖𝔞‖ ≤ 4(p + q + t)`, if
`a_n‖Y‖ ≤ p` and `a_n‖B‖ ≤ q` there. -/
theorem gauge_frameForm (hG : G.LieInput) (h : IsBoxFrame S G n β t Λ U v A)
    {b : Fin 4 × Site S.size} (hb : b ∈ bondsIn Λ) (hY : Y b.1 b.2 ∈ G.lieC)
    (hB : B b.1 b.2 ∈ G.lieC) (hp : S.spacing n * ‖Y b.1 b.2‖ ≤ p)
    (hq : S.spacing n * ‖B b.1 b.2‖ ≤ q) (hs : p + q + t ≤ 1 / 1024) :
    (expMul (S.spacing 0 : ℂ) Y (expMul (S.spacing 0 : ℂ) B U)).gauge v b.1 b.2 =
        expU ((Complex.I * (S.spacing 0 : ℂ)) • frameForm S v Y B A b.1 b.2) ∧
      frameForm S v Y B A b.1 b.2 ∈ G.lieC ∧
      S.spacing n * ‖frameForm S v Y B A b.1 b.2‖ ≤ 4 * (p + q + t) := by
  have h₀ := S.spacing_pos 0
  have hn := S.spacing_pos n
  have h₀n : S.spacing 0 ≤ S.spacing n := S.spacing_monotone n.zero_le
  have hA := h.norm_le b hb
  have hvx := h.gauge_mem b.2 (mem_bondsIn.1 hb).1
  have nn (X : Mat) : 0 ≤ S.spacing n * ‖X‖ := by positivity
  have small {X : Mat} {η : ℝ} (hX : S.spacing n * ‖X‖ ≤ η) : S.spacing 0 * ‖X‖ ≤ η :=
    (mul_le_mul_of_nonneg_right h₀n (norm_nonneg _)).trans hX
  have hp₀ := (nn _).trans hp
  have hq₀ := (nn _).trans hq
  have ht₀ := (nn _).trans hA
  obtain ⟨e₁, e₂⟩ := gauge_eq_expU_frameForm (Y := Y) (B := B) hG hvx (h.gauge_eq b hb) hY hB
    (G.lie_subset_lieC (h.form_mem b hb)) ((small hp).trans (by linarith))
    ((small hq).trans (by linarith)) ((small hA).trans (by linarith))
  refine ⟨e₁, e₂, ?_⟩
  -- the bound of a product of two exponentials
  have two {X X' : Form1 N S.size} {η η' : ℝ} (hX : S.spacing n * ‖X b.1 b.2‖ ≤ η)
      (hX' : S.spacing n * ‖X' b.1 b.2‖ ≤ η') (hη : η ≤ 1 / 256) (hη' : η' ≤ 1 / 256) :
      S.spacing n * ‖movedForm (S.spacing 0) X X' b.1 b.2‖ ≤ 2 * (η + η') := by
    have k₁ := norm_movedForm_sub_sub_le_of_le_one_div_32 h₀ X X' (μ := b.1) (x := b.2)
      ((small hX).trans (by linarith)) ((small hX').trans (by linarith))
    have k₂ : ‖movedForm (S.spacing 0) X X' b.1 b.2‖ ≤
        ‖movedForm (S.spacing 0) X X' b.1 b.2 - X' b.1 b.2 - X b.1 b.2‖ + ‖X' b.1 b.2‖ +
          ‖X b.1 b.2‖ := by
      refine le_trans (le_of_eq (congrArg norm ?_)) (norm_add₃_le (a := movedForm (S.spacing 0) X X'
        b.1 b.2 - X' b.1 b.2 - X b.1 b.2) (b := X' b.1 b.2) (c := X b.1 b.2))
      abel
    have k₃ : 256 * S.spacing 0 * ‖X' b.1 b.2‖ * ‖X b.1 b.2‖ ≤ ‖X b.1 b.2‖ := by
      have := (small hX').trans hη'
      have := mul_le_mul_of_nonneg_right this (norm_nonneg (X b.1 b.2))
      linarith
    have k₄ := mul_le_mul_of_nonneg_left (k₂.trans (add_le_add_left (add_le_add_left
      (k₁.trans k₃) _) _)) hn.le
    have := (nn _).trans hX'
    linarith
  have nY : S.spacing n * ‖AdF1 v Y b.1 b.2‖ ≤ p := by rwa [AdF1, G.opNorm_Ad hvx]
  have nB : S.spacing n * ‖AdF1 v B b.1 b.2‖ ≤ q := by rwa [AdF1, G.opNorm_Ad hvx]
  have := two nY (two nB hA (by linarith) (by linarith)) (by linarith) (by linarith)
  rw [frameForm]
  linarith

end IsBoxFrame

/-! ### The gauges of all the boxes -/

variable [CompactSpace G.carrier] {C : CubeSystem} {ℓ : Label C n} {P : OperationParams}
  {𝒳 : Finset (Finset (C.pi n ℓ.ord_le).Idx)}

omit [CompactSpace G.carrier] in
/-- **The gauges of the boxes as one function** (Core, the proof of `prop:second-configuration`:
`v = h₀₃(y_X)v_X(y_X)⁻¹ v_X`, and "continued by one"): if the reference field has a gauge as in (b)
in the box of each component `X` in the domain, there are a function `v` with values in `G` on all
the sites and a form `A` which are a gauge as in (b) in each of these boxes, with the value `w X`
of `v` at a given point `y X` of the box. -/
theorem Label.AreSmallOld.exists_boxFrames (h𝒳 : ℓ.AreSmallOld P 𝒳)
    {Y : Finset (C.pi n ℓ.ord_le).Idx} {U : Config N C.size}
    (hb : ∀ X ∈ 𝒳, X ⊆ Y → ∃ v A, IsBoxFrame C.toScales G n β t (ℓ.treatedBox P X) U v A)
    {y : Finset (C.pi n ℓ.ord_le).Idx → Site C.size}
    (hy : ∀ X ∈ 𝒳, X ⊆ Y → y X ∈ ℓ.treatedBox P X)
    {w : Finset (C.pi n ℓ.ord_le).Idx → GLN} (hw : ∀ X ∈ 𝒳, X ⊆ Y → w X ∈ G.carrier) :
    ∃ v A, (∀ x, v x ∈ G.carrier) ∧ ∀ X ∈ 𝒳, X ⊆ Y →
      IsBoxFrame C.toScales G n β t (ℓ.treatedBox P X) U v A ∧ v (y X) = w X := by
  classical
  choose! V 𝔸 hV using hb
  set f : Finset (C.pi n ℓ.ord_le).Idx → GLN := fun X ↦ w X * (V X (y X))⁻¹
  have hf (X) (hX : X ∈ 𝒳) (hXY : X ⊆ Y) : f X ∈ G.carrier :=
    mul_mem (hw X hX hXY) (inv_mem ((hV X hX hXY).gauge_mem _ (hy X hX hXY)))
  refine ⟨fun x ↦ if h : ∃ X, (X ∈ 𝒳 ∧ X ⊆ Y) ∧ x ∈ ℓ.treatedBox P X then
      f h.choose * V h.choose x else 1,
    fun μ x ↦ if h : ∃ X, (X ∈ 𝒳 ∧ X ⊆ Y) ∧ x ∈ ℓ.treatedBox P X then
      Ad (f h.choose) (𝔸 h.choose μ x) else 0, fun x ↦ ?_, fun X hX hXY ↦ ?_⟩
  · dsimp only
    split_ifs with h
    · exact mul_mem (hf _ h.choose_spec.1.1 h.choose_spec.1.2)
        ((hV _ h.choose_spec.1.1 h.choose_spec.1.2).gauge_mem _ h.choose_spec.2)
    · exact one_mem _
  · have key {x} (hx : x ∈ ℓ.treatedBox P X) :
        ∃ h : ∃ X, (X ∈ 𝒳 ∧ X ⊆ Y) ∧ x ∈ ℓ.treatedBox P X, h.choose = X := by
      refine ⟨⟨X, ⟨hX, hXY⟩, hx⟩, by_contra fun hne ↦ ?_⟩
      have h : ∃ X, (X ∈ 𝒳 ∧ X ⊆ Y) ∧ x ∈ ℓ.treatedBox P X := ⟨X, ⟨hX, hXY⟩, hx⟩
      exact disjoint_left.1 ((h𝒳 _ h.choose_spec.1.1).disjoint_unionSites (h𝒳 X hX) hne)
        ((h𝒳 _ h.choose_spec.1.1).treatedBox_subset_unionSites h.choose_spec.2)
          ((h𝒳 X hX).treatedBox_subset_unionSites hx)
    refine ⟨((hV X hX hXY).const_mul (hf X hX hXY)).congr (fun x hx ↦ ?_) (fun b hb ↦ ?_), ?_⟩
    · obtain ⟨h, he⟩ := key hx
      rw [dite_eq_left h, he]
    · obtain ⟨h, he⟩ := key (mem_bondsIn.1 hb).1
      rw [dite_eq_left h, he, AdF1]
    · obtain ⟨h, he⟩ := key (hy X hX hXY)
      dsimp only
      rw [dite_eq_left h, he, inv_mul_cancel_right]

end CoreLean.WilsonLoop
