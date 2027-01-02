module

public import CoreLean.WilsonLoop.Core.AnchorTwist
public import CoreLean.WilsonLoop.Core.CellCentreDistance
public import CoreLean.WilsonLoop.Core.LocalBoxGauge
public import CoreLean.WilsonLoop.Core.RelicLayer
public import CoreLean.WilsonLoop.Core.StepLayerIncrement

/-!
# The change of gauge at the anchors of a label

Core, `BALABAN_CORE.tex`, `lem:twist-interpolation`, `lem:anchor-reaction`. A matrix `X(y)` is given at each anchor `y` of the relic regions of a label. The function `l(X)` interpolates these values: near the anchor `y`, in a local
gauge, it is `X(y)` times a cut-off. The anchors of the scale `m` lie in the layer `m`, at the distance of at least a multiple of `a_m` from the other layers, and two of them are at the distance of at least `a_m`. So near a site at most one
anchor matters, and its scale is the layer of the site.

* `Label.anchors`: the anchors of all relic regions.
* `Label.IsAnchorField`: the values at the anchors, and the bounds in the unit of the layer of a site.
* `Label.Formation.exists_isAnchorField`: the function exists for a gauge field which is regular in the layers.

## References

* Core, `def:other-terms`(iii), `lem:twist-interpolation`, `lem:anchor-reaction`.
-/

@[expose] public section

open Finset
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open Blocks Transports LatticeKappa

variable {N : ℕ} {C : CubeSystem} {n : ℕ}

/-! ### Sums of forms -/

section Sums

variable {S : Scales} {U : Config N S.size} {a β k k' : ℝ} {j : ℕ} {x : Site S.size}

theorem isLinkBound_zero : IsLinkBound U a j β x 0 0 :=
  ⟨fun z _ ↦ unitNorm_zero.le, fun z _ γ _ ↦ by rw [gradIncrement_zero, mul_zero, zero_mul]⟩

theorem IsLinkBound.add [NeZero N] {A B : Form1 N S.size} (ha : 0 ≤ a) (hA : IsLinkBound U a j β x A k) (hB : IsLinkBound U a j β x B k') : IsLinkBound U a j β x (A + B) (k + k') :=
  ⟨fun z hz ↦ (unitNorm_add_le ha).trans (add_le_add (hA.1 z hz) (hB.1 z hz)), fun z hz γ hγ ↦ by
    have h₁ : a * S.spacing j * gradIncrement U (A + B) x z γ ≤ a * S.spacing j * (gradIncrement U A x z γ + gradIncrement U B x z γ) :=
      mul_le_mul_of_nonneg_left gradIncrement_add_le (mul_nonneg ha (S.spacing_pos j).le)
    have h₂ := hA.2 z hz γ hγ
    have h₃ := hB.2 z hz γ hγ
    rw [mul_add] at h₁
    rw [add_mul]
    linarith only [h₁, h₂, h₃]⟩

theorem IsLinkBound.sum [NeZero N] {ι : Type*} {T : ι → Form1 N S.size} (ha : 0 ≤ a) (I : Finset ι) (h : ∀ i ∈ I, IsLinkBound U a j β x (T i) k) : IsLinkBound U a j β x (∑ i ∈ I, T i) (I.card * k) := by
  classical
  induction I using Finset.induction_on with
  | empty =>
    rw [sum_empty, card_empty, Nat.cast_zero, zero_mul]
    exact isLinkBound_zero
  | insert i I hi ih =>
    rw [sum_insert hi, card_insert_of_notMem hi, Nat.cast_add, Nat.cast_one, add_comm (I.card : ℝ) 1, add_mul, one_mul]
    exact (h i (mem_insert_self i I)).add ha (ih fun i' hi' ↦ h i' (mem_insert_of_mem hi'))

end Sums

namespace Label

/-- **The anchors** of the relic regions of a label (Core, `def:other-terms`(iii)). -/
def anchors (ℓ : Label C n) : Finset (Site C.size) := ℓ.relics.biUnion C.relicAnchors

/-! ### The anchors and the layers -/

/-- An anchor of a relic region is a centre of a cell of its layer, and it is near the region. -/
theorem exists_of_mem_anchors {ℓ : Label C n} (f : ℓ.Formation) {y : Site C.size} (hy : y ∈ ℓ.anchors) : ∃ (q : ℕ × Finset (Site C.size)) (hq : q ∈ ℓ.relics), ℓ.toDomainSeq.toDomSeq.sc y = q.1 ∧ (∃ c : Site (C.cellNum q.1), (C.cells q.1 (ℓ.relic_scale_le_k hq)).centre c = y) ∧ ∃ p ∈ q.2, dinf y p ≤ C.L ^ q.1 := by
  obtain ⟨q, hq, hyq⟩ := mem_biUnion.1 hy
  have h₁ := f.anchor_layer hq hyq
  have h₂ := hyq
  rw [CubeSystem.relicAnchors, dite_eq_left (ℓ.relic_scale_le_k hq)] at h₂
  obtain ⟨-, ⟨c, hc⟩, h₃⟩ := mem_filter.1 h₂
  refine ⟨q, hq, le_antisymm ?_ (ℓ.le_sc_iff.2 h₁.1), ⟨c, hc⟩, h₃⟩
  by_contra h
  exact h₁.2 (ℓ.le_sc_iff.1 (by omega))

/-- **Near a site only anchors of its layer occur**. -/
theorem Formation.sc_eq_of_near {ℓ : Label C n} (f : ℓ.Formation) (hL : 28 ≤ C.L) (hM : 1 ≤ C.eM) {x w y : Site C.size} (hy : y ∈ ℓ.anchors) (hw : dinf x w ≤ C.L ^ ℓ.toDomainSeq.toDomSeq.sc x + 4) (h : 4 * dinf w y ≤ C.L ^ ℓ.toDomainSeq.toDomSeq.sc y) :
    ℓ.toDomainSeq.toDomSeq.sc y = ℓ.toDomainSeq.toDomSeq.sc x := by
  obtain ⟨q, hq, hsc, -, p, hp, hyp⟩ := exists_of_mem_anchors f hy
  obtain ⟨i, hi⟩ : ∃ i : ℕ, i = ℓ.toDomainSeq.toDomSeq.sc x := ⟨_, rfl⟩
  have hq₁ := ℓ.relic_scale q hq
  have hMR (j : ℕ) : 28 ≤ C.M * C.R j := by
    have h₁ : C.L ^ 1 ≤ C.M := Nat.pow_le_pow_right C.L_pos hM
    have h₂ : 1 ≤ C.R j := Nat.pow_pos C.L_pos
    exact (hL.trans ((pow_one C.L).symm.trans_le h₁)).trans (Nat.le_mul_of_pos_right _ h₂)
  rw [hsc] at h ⊢
  rw [← hi] at hw ⊢
  have h₁ := dinf_triangle x w p
  have h₂ := dinf_triangle w y p
  have hL₀ : 28 ≤ C.L ^ q.1 := hL.trans ((pow_one C.L).symm.trans_le (Nat.pow_le_pow_right C.L_pos hq₁.1))
  rcases lt_trichotomy q.1 i with h₃ | h₃ | h₃
  · have hx : x ∈ ℓ.Ω i := ℓ.le_sc_iff.1 hi.le
    have hin : i ≤ n := by
      by_contra h₄
      rw [ℓ.Ω_of_lt i (not_le.1 h₄)] at hx
      exact absurd hx (notMem_empty x)
    have h₄ := f.confinedRelics.2 q hq i h₃ hin x hx p hp
    have h₅ : C.L ^ q.1 ≤ C.L ^ i := Nat.pow_le_pow_right C.L_pos h₃.le
    have h₆ : 28 * C.L ^ i ≤ C.M * C.R i * C.L ^ i := Nat.mul_le_mul_right _ (hMR i)
    omega
  · exact h₃
  · have hx : x ∉ ℓ.Ω q.1 := fun h₄ ↦ by
      have h₅ := ℓ.le_sc_iff.2 h₄
      omega
    have h₄ := f.distGE_relic_compl q hq x (mem_compl.2 hx) p hp
    have h₅ : C.L ^ i ≤ C.L ^ q.1 := Nat.pow_le_pow_right C.L_pos h₃.le
    have h₆ : 28 * C.L ^ q.1 ≤ C.M * C.R q.1 * C.L ^ q.1 := Nat.mul_le_mul_right _ (hMR q.1)
    omega

/-- **Two anchors of a layer which are near the same site are equal**. -/
theorem Formation.anchor_unique {ℓ : Label C n} (f : ℓ.Formation) (hL : 28 ≤ C.L) {w w' y y' : Site C.size} (hy : y ∈ ℓ.anchors) (hy' : y' ∈ ℓ.anchors) (hs : ℓ.toDomainSeq.toDomSeq.sc y = ℓ.toDomainSeq.toDomSeq.sc y')
    (hw : dinf w w' ≤ 4) (h : 4 * dinf w y ≤ C.L ^ ℓ.toDomainSeq.toDomSeq.sc y) (h' : 4 * dinf w' y' ≤ C.L ^ ℓ.toDomainSeq.toDomSeq.sc y') : y = y' := by
  obtain ⟨q, hq, hsc, ⟨c, hc⟩, -⟩ := exists_of_mem_anchors f hy
  obtain ⟨q', hq', hsc', ⟨c', hc'⟩, -⟩ := exists_of_mem_anchors f hy'
  have hq₁ := ℓ.relic_scale q hq
  obtain ⟨m, X⟩ := q
  obtain ⟨m', X'⟩ := q'
  have hm : m = m' := hsc.symm.trans (hs.trans hsc')
  subst hm
  simp only at hsc hsc' hc hc' hq₁ c c'
  rw [hsc] at h
  rw [hsc'] at h'
  have h₁ := dinf_triangle y w y'
  have h₂ := dinf_triangle w w' y'
  have h₃ := dinf_comm y w
  have hL₀ : 28 ≤ C.L ^ m := hL.trans ((pow_one C.L).symm.trans_le (Nat.pow_le_pow_right C.L_pos hq₁.1))
  have h₄ : dinf y y' = C.L ^ m * dinf c c' := by
    rw [← hc, ← hc']
    exact C.toScales.dinf_centre_cells (ℓ.relic_scale_le_k hq) c c'
  have h₅ : dinf c c' = 0 := by
    by_contra h₆
    have h₇ : C.L ^ m ≤ C.L ^ m * dinf c c' := Nat.le_mul_of_pos_right _ (Nat.pos_of_ne_zero h₆)
    omega
  rw [← hc, ← hc', dinf_eq_zero.1 h₅]

/-- **The interpolation of values at the anchors** (Core, `lem:twist-interpolation`). The bounds at a site use the values at the anchors of the layer of the site only. -/
structure IsAnchorField [NeZero N] (ℓ : Label C n) (G : GaugeGroup N) (U : Config N C.size) (β C₀ r₀ : ℝ) (l : (Site C.size → Matrix (Fin N) (Fin N) ℂ) →ₗ[ℂ] Form0 N C.size) : Prop where
  self : ∀ X : Site C.size → Matrix (Fin N) (Fin N) ℂ, ∀ y ∈ ℓ.anchors, l X y = X y
  mem_lieC : ∀ X : Site C.size → Matrix (Fin N) (Fin N) ℂ, (∀ y, X y ∈ G.lieC) → ∀ z : Site C.size, l X z ∈ G.lieC
  mem_lie : ∀ X : Site C.size → Matrix (Fin N) (Fin N) ℂ, (∀ y, X y ∈ G.lie) → ∀ z : Site C.size, l X z ∈ G.lie
  /-- The size of the function and of its first and second differences near a site. -/
  size : ∀ (X : Site C.size → Matrix (Fin N) (Fin N) ℂ) (ν : ℝ) (x : Site C.size), 0 ≤ ν → (∀ y ∈ ℓ.anchors, ℓ.toDomainSeq.toDomSeq.sc y = ℓ.toDomainSeq.toDomSeq.sc x → ‖X y‖ ≤ ν) →
    ∀ z : Site C.size, dinf x z ≤ C.L ^ ℓ.toDomainSeq.toDomSeq.sc x + 2 → ‖l X z‖ ≤ ν ∧
      (∀ κ : Fin 4, C.toScales.spacing (ℓ.toDomainSeq.toDomSeq.sc x) * ‖Dfw (C.toScales.spacing 0 : ℂ) U κ (l X) z‖ ≤ C₀ * ν) ∧
      ∀ μ κ : Fin 4, C.toScales.spacing (ℓ.toDomainSeq.toDomSeq.sc x) ^ 2 * ‖Dfw (C.toScales.spacing 0 : ℂ) U μ (Dfw (C.toScales.spacing 0 : ℂ) U κ (l X)) z‖ ≤ C₀ * ν
  /-- The form of the change of gauge near a site. -/
  link : ∀ (X : Site C.size → Matrix (Fin N) (Fin N) ℂ) (ν : ℝ) (x : Site C.size), 0 ≤ ν → ν ≤ r₀ → (∀ y ∈ ℓ.anchors, ℓ.toDomainSeq.toDomSeq.sc y = ℓ.toDomainSeq.toDomSeq.sc x → ‖X y‖ ≤ ν) →
    IsLinkBound (S := C.toScales) U (C.toScales.spacing (ℓ.toDomainSeq.toDomSeq.sc x)) (ℓ.toDomainSeq.toDomSeq.sc x) β x (siteTwistForm (C.toScales.spacing 0 : ℂ) U (l X)) (2 * (C₀ * ν))

/-- **The interpolation exists for a gauge field which is regular in the layers**. The numbers `C₀` and `r₀` are absolute, and the constant of the regularity is small depending on the group, on `L`, and on the exponent. -/
theorem Formation.exists_isAnchorField [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier] [ConnectedSpace G.carrier] (hG : G.LieInput) {L : ℕ} (hL : 28 ≤ L) :
    ∃ (C₀ r₀ : ℝ) (m₀ : ℕ), 0 < C₀ ∧ 0 < r₀ ∧ ∀ β : ℝ, 0 < β → β < 1 → ∃ c : ℝ, 0 < c ∧ ∀ {C : CubeSystem}, C.L = L → m₀ ≤ C.eM → ∀ {n : ℕ} {ℓ : Label C n}, ℓ.Formation → ∀ {α : ℝ}, 0 ≤ α → α ≤ c → ∀ {F : GField G C.size},
      (∀ j, 1 ≤ j → j ≤ n → ∀ p ∈ plaquettesIn (ℓ.Ω j), (plaqDev F p : ℝ) ≤ α * (C.toScales.spacing 0 / C.toScales.spacing j) ^ 2) →
      (∀ j, 1 ≤ j → j ≤ n → ∀ b ∈ bondsIn (ℓ.Ω j), ‖current (C.toScales.spacing 0 : ℂ) hG F.toConfig b.1 b.2‖ ≤ α / C.toScales.spacing j ^ 3) →
      ∃ l : (Site C.size → Matrix (Fin N) (Fin N) ℂ) →ₗ[ℂ] Form0 N C.size, ℓ.IsAnchorField G F.toConfig β C₀ r₀ l := by
  obtain ⟨t₀, C₀, r₀, ht₀, hC₀, hr₀, Htw⟩ := IsBoxFrame.exists_isAnchorTwist (N := N)
  obtain ⟨m₁, B₀, Hbox⟩ := exists_boxGauge_on (N := N) (G := G) hG (L := L) (by omega)
  obtain ⟨c₁, B, B', hc₁, hB, hBB, Hb⟩ := Hbox m₁ le_rfl
  refine ⟨C₀, r₀, m₁ + 1, hC₀, hr₀, fun β hβ₀ hβ₁ ↦ ?_⟩
  have hB' : 0 ≤ B' β := hB.trans (hBB β).1
  refine ⟨min c₁ (t₀ / (B' β + 1)), lt_min hc₁ (by positivity), ?_⟩
  intro C hCL heM n ℓ f α hα hαc F hplaq hcur
  have hL' : 28 ≤ C.L := hCL ▸ hL
  have hαt : B' β * α ≤ t₀ := by
    have h₁ : α ≤ t₀ / (B' β + 1) := hαc.trans (min_le_right _ _)
    have h₂ := (le_div_iff₀ (by positivity)).1 h₁
    linarith only [h₂, hα]
  obtain ⟨sc, hsc⟩ : ∃ sc : Site C.size → ℕ, sc = fun x ↦ ℓ.toDomainSeq.toDomSeq.sc x := ⟨_, rfl⟩
  have hscx (x : Site C.size) : ℓ.toDomainSeq.toDomSeq.sc x = sc x := by rw [hsc]
  have ha₀ : 0 < C.toScales.spacing 0 := C.toScales.spacing_pos 0
  have hU : IsGField G F.toConfig := GField.isGField_toConfig F
  have hM : 28 * C.L ^ m₁ ≤ C.M := by
    have h₁ : C.L ^ (m₁ + 1) ≤ C.M := Nat.pow_le_pow_right C.L_pos heM
    have h₂ : 28 * C.L ^ m₁ ≤ C.L ^ (m₁ + 1) := by
      rw [pow_succ']
      exact Nat.mul_le_mul_right _ hL'
    exact h₂.trans h₁
  -- the function at one anchor
  have hone : ∀ y ∈ ℓ.anchors, ∃ l : Matrix (Fin N) (Fin N) ℂ →ₗ[ℂ] Form0 N C.size, IsAnchorTwist C.toScales G F.toConfig (sc y) β C₀ r₀ y l := by
    intro y hy
    obtain ⟨q, hq, hsq, -, p, hp, hyp⟩ := exists_of_mem_anchors f hy
    obtain ⟨m, hm⟩ : ∃ m : ℕ, m = sc y := ⟨_, rfl⟩
    have hmq : q.1 = m := by rw [hm, ← hscx, hsq]
    have hq₁ := ℓ.relic_scale q hq
    have hmk : m ≤ C.k := hmq ▸ ℓ.relic_scale_le_k hq
    rw [← hm]
    rw [hmq] at hq₁ hyp
    have hL₀ : 28 ≤ C.L ^ m := hL'.trans ((pow_one C.L).symm.trans_le (Nat.pow_le_pow_right C.L_pos hq₁.1))
    have hML : C.L ^ m ≤ C.L ^ m₁ * C.L ^ m := Nat.le_mul_of_pos_left _ (Nat.pow_pos C.L_pos)
    have hsize : 56 * C.L ^ m ≤ C.size := by
      have h₁ : C.L ^ (m + 1) ≤ C.L ^ (C.mT + C.k) := Nat.pow_le_pow_right C.L_pos (by have := C.eM_le_mT; omega)
      have h₂ : 28 * C.L ^ m ≤ C.L ^ (m + 1) := by
        rw [pow_succ']
        exact Nat.mul_le_mul_right _ hL'
      have h₃ : C.size = 2 * C.L ^ (C.mT + C.k) := rfl
      omega
    obtain ⟨Y, hY⟩ : ∃ Y : Finset (Site C.size), Y = siteBox y (22 * (C.L ^ m₁ * C.L ^ m) + 4 * C.L ^ m) := ⟨_, rfl⟩
    have hYΩ : Y ⊆ ℓ.Ω m := fun z hz ↦ by
      by_contra h
      have h₁ := f.distGE_relic_compl q hq z (mem_compl.2 (hmq ▸ h)) p hp
      rw [hmq] at h₁
      have h₂ := dinf_triangle z y p
      have h₃ : dinf z y ≤ 22 * (C.L ^ m₁ * C.L ^ m) + 4 * C.L ^ m := mem_siteBox.1 (hY ▸ hz)
      have h₄ : 28 * (C.L ^ m₁ * C.L ^ m) ≤ C.M * C.R m * C.L ^ m := by
        rw [← mul_assoc]
        exact Nat.mul_le_mul_right _ (hM.trans (Nat.le_mul_of_pos_right _ (Nat.pow_pos C.L_pos)))
      omega
    have hreg : SupportField.restrict Y F ∈ regularFields ℓ.toDomainSeq Y hG α := by
      have hle {j : ℕ} {z : Site C.size} (hz : z ∈ ℓ.Ω j) : j ≤ n := by
        by_contra h
        rw [ℓ.Ω_of_lt j (not_le.1 h)] at hz
        exact absurd hz (notMem_empty z)
      refine (restrict_mem_regularFields_iff F).2 ⟨fun j _ p hp ↦ ?_, fun j _ b hb hbj ↦ ?_⟩
      · rcases Nat.eq_zero_or_pos j with rfl | hj
        · have h₁ := hplaq m hq₁.1 hq₁.2 p (plaquettesIn_mono (inter_subset_left.trans hYΩ) hp)
          refine h₁.trans (mul_le_mul_of_nonneg_left ?_ hα)
          rw [div_self ha₀.ne', one_pow]
          exact pow_le_one₀ (div_nonneg ha₀.le (C.toScales.spacing_pos m).le) ((div_le_one (C.toScales.spacing_pos m)).2 (C.toScales.spacing_monotone (Nat.zero_le m)))
        · have hp' : p ∈ plaquettesIn (ℓ.Ω j) := plaquettesIn_mono inter_subset_right hp
          exact hplaq j hj (hle ((mem_plaquettesIn.1 hp').2 (mem_plaqCorners_self p.1 p.2.1 p.2.2))) p hp'
      · rcases Nat.eq_zero_or_pos j with rfl | hj
        · have h₁ := hcur m hq₁.1 hq₁.2 b (bondsIn_mono hYΩ (innerBondsIn_subset_bondsIn Y hb))
          exact h₁.trans (div_le_div_of_nonneg_left hα (pow_pos ha₀ 3) (pow_le_pow_left₀ ha₀.le (C.toScales.spacing_monotone (Nat.zero_le m)) 3))
        · exact hcur j hj (hle (mem_bondsIn.1 hbj).1) b hbj
    obtain ⟨x₀, hx₀⟩ : ∃ x₀ : Site C.size, x₀ = fun μ ↦ y μ - ((4 * C.L ^ m : ℕ) : ZMod C.size) := ⟨_, rfl⟩
    obtain ⟨v, A, hvA⟩ := Hb (S := C.toScales) hCL ℓ.toDomainSeq (by omega) le_rfl (n := m) hmk (x₀ := x₀) (q := 2 * (4 * C.L ^ m) + 1) (Nat.succ_pos _) (by omega) (by omega) (Y := Y) hYΩ
      (fun y' hy' z hz ↦ by
        have h₁ : dinf y' y ≤ 4 * C.L ^ m := dinf_le_of_mem_box_sub (by rwa [hx₀] at hy')
        have h₂ : ¬dinf z y ≤ 22 * (C.L ^ m₁ * C.L ^ m) + 4 * C.L ^ m := fun h ↦ hz (hY ▸ mem_siteBox.2 h)
        have h₃ := dinf_triangle z y' y
        have h₄ := dinf_comm z y'
        have h₅ : C.toScales.L ^ m₁ * C.toScales.L ^ m = C.L ^ m₁ * C.L ^ m := rfl
        omega) hα (hαc.trans (min_le_left _ _)) hreg
    have hframe : IsBoxFrame C.toScales G m β (B' β * α) (siteBox y (4 * C.L ^ m)) F.toConfig v A :=
      (hvA.isBoxFrame β hβ₀ hβ₁).mono (by rw [hx₀]; exact siteBox_subset_box y (4 * C.L ^ m))
    exact Htw hG hU (by omega) (by omega) hβ₀.le hβ₁.le hαt hframe
  choose! l₁ hl₁ using hone
  obtain ⟨l, hl⟩ : ∃ l : (Site C.size → Matrix (Fin N) (Fin N) ℂ) →ₗ[ℂ] Form0 N C.size, ∀ X z, l X z = ∑ y ∈ ℓ.anchors, l₁ y (X y) z :=
    ⟨∑ y ∈ ℓ.anchors, (l₁ y).comp (LinearMap.proj y), fun X z ↦ by
      rw [LinearMap.sum_apply, Finset.sum_apply]
      rfl⟩
  -- near a site at most one anchor matters
  obtain ⟨P, hP⟩ : ∃ P : Site C.size → Site C.size → Prop, ∀ z y, P z y ↔ ∃ w, dinf z w ≤ 2 ∧ 4 * dinf w y ≤ C.L ^ sc y := ⟨fun z y ↦ ∃ w, dinf z w ≤ 2 ∧ 4 * dinf w y ≤ C.L ^ sc y, fun _ _ ↦ Iff.rfl⟩
  have hzero {z y : Site C.size} (hy : y ∈ ℓ.anchors) (h : ¬P z y) (X : Matrix (Fin N) (Fin N) ℂ) (w : Site C.size) (hw : dinf z w ≤ 2) : l₁ y X w = 0 :=
    (hl₁ y hy).zero X w (by
      by_contra h₁
      exact h ((hP z y).2 ⟨w, hw, not_lt.1 h₁⟩))
  have hnear {x z y : Site C.size} (hz : dinf x z ≤ C.L ^ sc x + 2) (hy : y ∈ ℓ.anchors) (h : P z y) : sc y = sc x := by
    obtain ⟨w, hw, h₁⟩ := (hP z y).1 h
    have h₂ := dinf_triangle x z w
    have h₃ := f.sc_eq_of_near hL' (by omega) (x := x) (w := w) hy (by rw [hscx]; omega) (by rw [hscx]; exact h₁)
    rwa [hscx, hscx] at h₃
  have huniq {x z y y' : Site C.size} (hz : dinf x z ≤ C.L ^ sc x + 2) (hy : y ∈ ℓ.anchors) (hy' : y' ∈ ℓ.anchors) (h : P z y) (h' : P z y') : y = y' := by
    obtain ⟨w, hw, h₁⟩ := (hP z y).1 h
    obtain ⟨w', hw', h₁'⟩ := (hP z y').1 h'
    have h₂ := dinf_triangle w z w'
    have h₃ := dinf_comm w z
    exact f.anchor_unique hL' (w := w) (w' := w') hy hy' (by rw [hscx, hscx, hnear hz hy h, hnear hz hy' h']) (by omega) (by rw [hscx]; exact h₁) (by rw [hscx]; exact h₁')
  have hloc (x z : Site C.size) (hz : dinf x z ≤ C.L ^ sc x + 2) : (∀ y ∈ ℓ.anchors, ¬P z y) ∨ ∃ y₀ ∈ ℓ.anchors, sc y₀ = sc x ∧ ∀ y ∈ ℓ.anchors, y ≠ y₀ → ¬P z y := by
    by_cases h : ∃ y₀ ∈ ℓ.anchors, P z y₀
    · obtain ⟨y₀, hy₀, h₀⟩ := h
      exact .inr ⟨y₀, hy₀, hnear hz hy₀ h₀, fun y hy hne h₁ ↦ hne (huniq hz hy hy₀ h₁ h₀)⟩
    · exact .inl fun y hy h₁ ↦ h ⟨y, hy, h₁⟩
  have hval (X : Site C.size → Matrix (Fin N) (Fin N) ℂ) {z y₀ : Site C.size} (hy₀ : y₀ ∈ ℓ.anchors) (h : ∀ y ∈ ℓ.anchors, y ≠ y₀ → ¬P z y) (w : Site C.size) (hw : dinf z w ≤ 2) : l X w = l₁ y₀ (X y₀) w := by
    rw [hl]
    exact sum_eq_single y₀ (fun y hy hne ↦ hzero hy (h y hy hne) (X y) w hw) fun h₁ ↦ absurd hy₀ h₁
  have hval₀ (X : Site C.size → Matrix (Fin N) (Fin N) ℂ) {z : Site C.size} (h : ∀ y ∈ ℓ.anchors, ¬P z y) (w : Site C.size) (hw : dinf z w ≤ 2) : l X w = 0 := by
    rw [hl]
    exact sum_eq_zero fun y hy ↦ hzero hy (h y hy) (X y) w hw
  have hzz (z : Site C.size) : dinf z z ≤ 2 := (dinf_self z).trans_le (Nat.zero_le _)
  have hz₁ (z : Site C.size) (μ : Fin 4) : dinf z (z + unit _ μ) ≤ 1 := (dinf_comm _ _).trans_le (dinf_add_unit z μ)
  have hself (z : Site C.size) : dinf z z ≤ C.L ^ sc z + 2 := (dinf_self z).trans_le (Nat.zero_le _)
  refine ⟨l, ⟨fun X y hy ↦ ?_, fun X hX z ↦ ?_, fun X hX z ↦ ?_, fun X ν x hν hXν z hz ↦ ?_, fun X ν x hν hνr hXν ↦ ?_⟩⟩
  · have h₀ : P y y := (hP y y).2 ⟨y, hzz y, by rw [dinf_self]; exact Nat.zero_le _⟩
    rw [hval X hy (fun y' hy' hne h₁ ↦ hne (huniq (hself y) hy' hy h₁ h₀)) y (hzz y)]
    exact (hl₁ y hy).self (X y)
  · rw [hl]
    exact (G.lieCSubmodule hG).sum_mem fun y hy ↦ (hl₁ y hy).mem_lieC (X y) (hX y) z
  · rcases hloc z z (hself z) with h | ⟨y₀, hy₀, -, h⟩
    · rw [hval₀ X h z (hzz z)]
      exact GaugeGroup.zero_mem_lie (G := G)
    · rw [hval X hy₀ h z (hzz z)]
      exact (hl₁ y₀ hy₀).mem_lie (X y₀) (hX y₀) z
  · rw [hscx] at hz ⊢
    have hz₂ (μ κ : Fin 4) : dinf z (z + unit _ μ + unit _ κ) ≤ 2 := (dinf_triangle z (z + unit _ μ) _).trans (Nat.add_le_add (hz₁ z μ) (hz₁ _ κ))
    rcases hloc x z hz with h | ⟨y₀, hy₀, hs, h⟩
    · have hAd (W : (Matrix (Fin N) (Fin N) ℂ)ˣ) : Ad W (0 : Matrix (Fin N) (Fin N) ℂ) = 0 := by simp [Ad]
      have h₀ := hval₀ X h
      refine ⟨by rw [h₀ z (hzz z), norm_zero]; exact hν, fun κ ↦ ?_, fun μ κ ↦ ?_⟩
      · rw [Dfw, h₀ z (hzz z), h₀ _ ((hz₁ z κ).trans one_le_two), hAd, sub_zero, smul_zero, norm_zero, mul_zero]
        exact mul_nonneg hC₀.le hν
      · rw [Dfw, Dfw, Dfw, h₀ z (hzz z), h₀ _ ((hz₁ z κ).trans one_le_two), h₀ _ ((hz₁ z μ).trans one_le_two), h₀ _ (hz₂ μ κ), hAd, hAd, sub_zero, smul_zero, hAd, sub_zero, smul_zero, norm_zero, mul_zero]
        exact mul_nonneg hC₀.le hν
    · have h₀ := hval X hy₀ h
      have h₁ : ‖X y₀‖ ≤ ν := hXν y₀ hy₀ (by rw [hscx, hscx, hs])
      have h₂ := hl₁ y₀ hy₀
      have h₃ : C₀ * ‖X y₀‖ ≤ C₀ * ν := mul_le_mul_of_nonneg_left h₁ hC₀.le
      rw [← hs]
      refine ⟨by rw [h₀ z (hzz z)]; exact (h₂.norm_le (X y₀) z).trans h₁, fun κ ↦ ?_, fun μ κ ↦ ?_⟩
      · rw [Dfw, h₀ z (hzz z), h₀ _ ((hz₁ z κ).trans one_le_two)]
        exact (h₂.diff_le (X y₀) κ z).trans h₃
      · rw [Dfw, Dfw, Dfw, h₀ z (hzz z), h₀ _ ((hz₁ z κ).trans one_le_two), h₀ _ ((hz₁ z μ).trans one_le_two), h₀ _ (hz₂ μ κ)]
        exact (h₂.second_diff_le (X y₀) μ κ z).trans h₃
  · rw [hscx]
    obtain ⟨T, hT⟩ : ∃ T : Site C.size → Form1 N C.size, ∀ y, T y = siteTwistForm (C.toScales.spacing 0 : ℂ) F.toConfig (l₁ y (X y)) := ⟨_, fun _ ↦ rfl⟩
    have hT₀ (μ : Fin 4) (w : Site C.size) (g : Form0 N C.size) (h₁ : g w = 0) (h₂ : g (w + unit _ μ) = 0) : siteTwistForm (C.toScales.spacing 0 : ℂ) F.toConfig g μ w = 0 := by
      have h : -Ad (F.toConfig μ w) (0 : Matrix (Fin N) (Fin N) ℂ) = 0 := by simp [Ad]
      rw [siteTwistForm, h₁, h₂, h, psi_zero_left (by rw [norm_zero]; norm_num), smul_zero]
    have hstar {z w : Site C.size} (hw : dinf z w ≤ 1) (μ : Fin 4) : dinf z w ≤ 2 ∧ dinf z (w + unit _ μ) ≤ 2 :=
      ⟨hw.trans one_le_two, (dinf_triangle z w _).trans (Nat.add_le_add hw (hz₁ w μ))⟩
    -- the form near a site is that of the anchors of a small set
    have hform (z : Site C.size) (hz : dinf x z ≤ C.L ^ sc x + 2) : ∃ I ⊆ ℓ.anchors, I.card ≤ 1 ∧ (∀ y ∈ I, sc y = sc x) ∧ ∀ I' ⊆ ℓ.anchors, I ⊆ I' → ∀ (μ : Fin 4) (w : Site C.size), dinf z w ≤ 1 →
        siteTwistForm (C.toScales.spacing 0 : ℂ) F.toConfig (l X) μ w = (∑ y ∈ I', T y) μ w := by
      rcases hloc x z hz with h | ⟨y₀, hy₀, hs, h⟩
      · refine ⟨∅, empty_subset _, by rw [card_empty]; exact Nat.zero_le 1, fun y hy ↦ absurd hy (notMem_empty y), fun I' hI' _ μ w hw ↦ ?_⟩
        rw [hT₀ μ w (l X) (hval₀ X h w (hstar hw μ).1) (hval₀ X h _ (hstar hw μ).2), Finset.sum_apply, Finset.sum_apply]
        refine (sum_eq_zero fun y hy ↦ ?_).symm
        rw [hT]
        exact hT₀ μ w (l₁ y (X y)) (hzero (hI' hy) (h y (hI' hy)) (X y) w (hstar hw μ).1) (hzero (hI' hy) (h y (hI' hy)) (X y) _ (hstar hw μ).2)
      · refine ⟨{y₀}, singleton_subset_iff.2 hy₀, (card_singleton y₀).le, fun y hy ↦ by rw [mem_singleton.1 hy, hs], fun I' hI' hI μ w hw ↦ ?_⟩
        rw [Finset.sum_apply, Finset.sum_apply, sum_eq_single y₀ (fun y hy hne ↦ ?_) fun h₁ ↦ absurd (hI (mem_singleton_self y₀)) h₁]
        · rw [hT, siteTwistForm, siteTwistForm, hval X hy₀ h w (hstar hw μ).1, hval X hy₀ h _ (hstar hw μ).2]
        · rw [hT]
          exact hT₀ μ w (l₁ y (X y)) (hzero (hI' hy) (h y (hI' hy) hne) (X y) w (hstar hw μ).1) (hzero (hI' hy) (h y (hI' hy) hne) (X y) _ (hstar hw μ).2)
    have hsum (I : Finset (Site C.size)) (hI : I ⊆ ℓ.anchors) (hIs : ∀ y ∈ I, sc y = sc x) (hc : I.card ≤ 2) :
        IsLinkBound (S := C.toScales) F.toConfig (C.toScales.spacing (sc x)) (sc x) β x (∑ y ∈ I, T y) (2 * (C₀ * ν)) := by
      refine (IsLinkBound.sum (C.toScales.spacing_pos (sc x)).le I (k := C₀ * ν) fun y hy ↦ ?_).mono (mul_le_mul_of_nonneg_right (by exact_mod_cast hc) (mul_nonneg hC₀.le hν))
      have h₁ : ‖X y‖ ≤ ν := hXν y (hI hy) (by rw [hscx, hscx, hIs y hy])
      have h₂ := (hl₁ y (hI hy)).link (X y) (h₁.trans hνr) x
      rw [hIs y hy] at h₂
      rw [hT]
      exact h₂.mono (mul_le_mul_of_nonneg_left h₁ hC₀.le)
    refine ⟨fun z hz ↦ ?_, fun z hz γ hγ ↦ ?_⟩
    · obtain ⟨I, hI, hc, hs, h⟩ := hform z (((dinf_le_d1 x z).trans hz).trans (Nat.le_add_right _ _))
      rw [unitNorm_congr_form (fun μ w hw ↦ h I hI Subset.rfl μ w hw)]
      exact (hsum I hI hs (hc.trans one_le_two)).1 z hz
    · obtain ⟨I, hI, hc, hs, h⟩ := hform z (((dinf_le_d1 x z).trans hz).trans (Nat.le_add_right _ _))
      obtain ⟨I', hI', hc', hs', h'⟩ := hform x (hself x)
      have hII : I ∪ I' ⊆ ℓ.anchors := union_subset hI hI'
      rw [gradIncrement_congr_form (fun μ w hw ↦ h' (I ∪ I') hII subset_union_right μ w hw) fun μ w hw ↦ h (I ∪ I') hII subset_union_left μ w hw]
      refine (hsum (I ∪ I') hII (fun y hy ↦ ?_) ((card_union_le I I').trans (Nat.add_le_add hc hc'))).2 z hz γ hγ
      rcases mem_union.1 hy with h₁ | h₁
      · exact hs y h₁
      · exact hs' y h₁

end Label

end CoreLean.WilsonLoop

end
