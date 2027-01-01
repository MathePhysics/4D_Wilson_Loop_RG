module

public import CoreLean.WilsonLoop.Core.BoxGaugeRegular
public import CoreLean.WilsonLoop.Core.LocalisedSequence
public import CoreLean.WilsonLoop.Core.MinimalSequenceDepth

/-!
# The gauge of a cube for a field which is regular near the cube

Core, `BALABAN_CORE.tex`, `prop:landau-variants`, as it is used in the proof of `prop:lumped-real` for the kernels (K5): on a cube of a fixed side in units of `a_n` a gauge field which is regular on a neighbourhood `Y ⊆ Ω_n` of the cube is `e^{ia₀A}` in a gauge, where `a_n‖A‖`, `a_n²‖∇A‖` and
`a_n³‖D*D A‖` are at most a constant times the constant of the regularity. In `exists_boxGauge_of_mem_regularFields` the field is regular on a set which contains `Ω₁`. Here it is regular on `Y` only: the sequence localised to `Y` has its first domain in `Y`, and near the cube its domain of the order `n` contains
the same points.

* `exists_boxGauge_on`: the gauge.
-/

@[expose] public section

open Finset
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open Blocks DomainSeq

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier] [ConnectedSpace G.carrier]

/-- **The gauge of a cube for a field which is regular near the cube** (Core, `prop:landau-variants`). For `m` large there are `c > 0` and `B` with the following property. Let `□` be a cube of side `q ≤ 104 L^m a_n`, and let the points within the distance `22 L^m a_n` of `□` lie in `Y ⊆ Ω_n`. A gauge field which
is regular on `Y` with a constant `α ≤ c` has on `□` a gauge with the bounds `B α`. The bounds of the Hölder numbers are `B₀(β)L^m`, where `B₀` does not depend on `m`. -/
theorem exists_boxGauge_on (hG : G.LieInput) {L : ℕ} (hL : 5 ≤ L) :
    ∃ (m₀ : ℕ) (B₀ : ℝ → ℝ), ∀ m : ℕ, m₀ ≤ m → ∃ (c B : ℝ) (B' : ℝ → ℝ), 0 < c ∧ 0 ≤ B ∧ (∀ β, B ≤ B' β ∧ B' β = B₀ β * (L : ℝ) ^ m) ∧ ∀ {S : Scales}, S.L = L → ∀ {e : ℕ} {he : e ≤ S.mT} {R : ℕ} [NeZero R] (D : DomainSeq S e he R), m ≤ e → 27 ≤ R →
      ∀ {n : ℕ}, n ≤ S.k → ∀ {x₀ : Site S.size} {q : ℕ}, 0 < q → q ≤ 104 * (S.L ^ m * S.L ^ n) → q + S.L ^ n ≤ S.size → ∀ {Y : Finset (Site S.size)}, Y ⊆ D.Ω n →
      (∀ y ∈ Cubes.box x₀ fun _ ↦ q, ∀ z ∉ Y, 22 * (S.L ^ m * S.L ^ n) < dinf y z) →
      ∀ {α : ℝ}, 0 ≤ α → α ≤ c → ∀ {F : GField G S.size}, SupportField.restrict Y F ∈ regularFields D Y hG α →
      ∃ (v : Site S.size → (Matrix (Fin N) (Fin N) ℂ)ˣ) (A : Form1 N S.size), IsSmallBoxGauge S G n (B * α) (fun β ↦ B' β * α) (Cubes.box x₀ fun _ ↦ q) F.toConfig v A := by
  obtain ⟨m₀, c, B, B', hc, hB, hBB, H⟩ := exists_boxGauge_of_mem_regularFields (G := G) hG hL
  refine ⟨m₀, B', fun m hm => ?_⟩
  have hLm : (0 : ℝ) < (L : ℝ) ^ m := pow_pos (by exact_mod_cast (by omega : 0 < L)) _
  refine ⟨c / (L : ℝ) ^ m, B * (L : ℝ) ^ m, fun β ↦ B' β * (L : ℝ) ^ m, div_pos hc hLm, by positivity, fun β ↦ ⟨mul_le_mul_of_nonneg_right (hBB β) hLm.le, rfl⟩, ?_⟩
  intro S hSL e he R _ D hme hR n hn x₀ q hq hq' hqS Y hY hbox α hα hαc F hF
  subst hSL
  have hmT : m ≤ S.mT := hme.trans he
  have hLp : 0 < S.L ^ m * S.L ^ n := Nat.mul_pos (pow_pos S.L_pos _) (pow_pos S.L_pos _)
  -- the sequence localised to `Y`
  obtain ⟨D', hD'⟩ : ∃ D', D' = D.localisedSeq m 1 Y hmT hme hR n hn := ⟨_, rfl⟩
  have hsub : ∀ i, D'.Ω i ⊆ D.Ω i := fun i => by rw [hD']; exact localisedSeq_Ω_subset i
  have hF' : SupportField.restrict Y F ∈ regularFields D' Y hG α :=
    ⟨fun j hj p hp => hF.1 j hj p (plaquettesIn_mono (Finset.inter_subset_inter_left (hsub j)) hp), fun j hj b hb hb' => hF.2 j hj b hb (bondsIn_mono (hsub j) hb')⟩
  have hnb : siteNbhd (Cubes.box x₀ fun _ ↦ q) (S.L ^ m * S.L ^ n) ⊆ Y ∩ D'.Ω n := fun x hx => by
    obtain ⟨y, hy, hxy⟩ := mem_siteNbhd.1 hx
    have hfar : ∀ z ∉ Y, 21 * (S.L ^ m * S.L ^ n) < dinf x z := fun z hz => by
      have h1 := hbox y hy z hz
      have h2 := dinf_triangle y x z
      rw [dinf_comm y x] at h2
      omega
    have hxY : x ∈ Y := by
      by_contra h
      have h1 := hfar x h
      rw [dinf_self] at h1
      omega
    refine mem_inter.2 ⟨hxY, ?_⟩
    rw [hD', localisedSeq_Ω_of_le le_rfl]
    refine mem_inter.2 ⟨hY hxY, mem_minimalDomain_of_distGE (by omega) fun z hz w hw => ?_⟩
    obtain rfl := mem_singleton.1 hw
    have h1 := hfar z (mem_compl.1 hz)
    have h2 := minimalDepth_le_twenty_mul (S := S) (Nat.one_le_pow _ _ S.L_pos : 1 ≤ S.L ^ m) n
    rw [mul_assoc] at h2
    rw [dinf_comm]
    omega
  obtain ⟨v, A, h⟩ := H rfl D' (Nat.pow_le_pow_right S.L_pos hm) le_rfl le_rfl hn hq hq' hqS (by rw [hD']; exact localisedSeq_Ω_one_subset) hnb hα
    (by push_cast; rwa [le_div_iff₀ hLm, mul_comm] at hαc) hF'
  have hbY : (Cubes.box x₀ fun _ ↦ q) ⊆ Y := fun x hx => (mem_inter.1 (hnb (mem_siteNbhd.2 ⟨x, hx, by rw [dinf_self]; omega⟩))).1
  have hFF : EqOnBondsIn (Cubes.box x₀ fun _ ↦ q) ((SupportField.restrict Y F).extend 1).toConfig F.toConfig := fun b hb =>
    congrArg (fun g : G.carrier => (g : (Matrix (Fin N) (Fin N) ℂ)ˣ)) (SupportField.extend_of_mem 1 (SupportField.restrict Y F) (bondsIn_mono hbY hb))
  have e1 : B * (((S.L ^ m : ℕ) : ℝ) * α) = B * (S.L : ℝ) ^ m * α := by push_cast; ring
  rw [e1] at h
  have e2 (β : ℝ) : B' β * (((S.L ^ m : ℕ) : ℝ) * α) = B' β * (S.L : ℝ) ^ m * α := by push_cast; ring
  exact ⟨v, A, h.norm_le, h.unitNorm_le, h.norm_Ds2_D1_le, fun β hβ hβ1 => e2 β ▸ (h.isBoxFrame β hβ hβ1).congr_field hFF⟩

end CoreLean.WilsonLoop

end
