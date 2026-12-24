module

public import CoreLean.WalkDirichletTransport
public import CoreLean.WalkVectorDirichletWideKernel

@[expose] public section

/-! Averaging transport data for the retained scalar projection kernels. -/

namespace CoreLean
namespace WalkLocal

open Lattices SeqDom WalkBridge SFBounds SequenceOperators SFLocal SmallFieldBlocks SmallFieldDecay
open scoped Matrix.Norms.L2Operator

variable {N : ℕ} [NeZero N]
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

/-- A field agreeing with the wide perturbation near the retained domain
has bounded averaging transports on the original and clipped sequences. -/
theorem retained_walk_average_transports_of_boundary
    (h₀ : ℕ) (hh₀ : 1 ≤ h₀) (G : GaugeGroup N) (hGc : IsClosed G.mats)
    (hG : G.LieInput) (hconn : IsConnected (G.carrier : Set Matˣ)) (L : ℕ) (hL : 3 ≤ L) :
    ∃ a_w : ℝ, 0 < a_w ∧
      ∀ (S : SeqDom), S.L = L → SequenceAverages.hS S = h₀ →
        ∀ (hM : 12 ≤ S.L ^ S.mM) (hR : 12 * S.L ≤ S.R)
          {e m' : ℕ} (hme : m' + 1 ≤ e) (heM : e + 1 ≤ S.mM),
          21 * (S.L : ℝ) * (S.L : ℝ) ^ S.mM ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ) →
          (∀ l, 4 * SequenceAverages.hS S + 4 ≤ MultiscaleAverages.nn (SequenceAverages.hS S) S.mT S.k l) →
          ∀ {ΩD : Set (Tor (ellT S.L S.mT))} (hD : GridDirichlet S hM hR ΩD),
            WideDom S (S.ef ⁻¹' ΩD) →
            ∀ (U₀ : Config N (SequenceAverages.N0 S)) (α₀ : ℝ), 0 ≤ α₀ →
              LatticeKappa.IsGField G U₀ →
              (S.toDomSeq).RegWide G S.mM U₀ α₀ (dirichletRegularSites S ΩD) →
              ∀ (A : Form1 N (SequenceAverages.N0 S)),
                (∀ μ x, x ∈ nearD S (S.ef ⁻¹' ΩD) → A μ x ∈ G.lieC) →
              ∀ α₁ : ℝ, 0 ≤ α₁ → RegCovFieldOn S (nearD S (S.ef ⁻¹' ΩD)) U₀ A α₁ →
              ∀ U : Config N (SequenceAverages.N0 S),
                (∀ μ x, U μ x ∈ G.complexified) →
                (∀ μ x, x ∈ nearD S (S.ef ⁻¹' ΩD) →
                  U μ x = expU (Complex.I • A μ x) * U₀ μ x) →
                (S.L : ℝ) ^ S.mM * α₀ + α₁ ≤ a_w →
                (∀ y ∈ detB S.toDomSeq, ∀ x Z,
                  ‖Ad (Wf S U y x) Z‖ ≤ 2 * ‖Z‖ ∧ ‖Ad (Wf S U y x)⁻¹ Z‖ ≤ 2 * ‖Z‖) ∧
                (∀ f, piF0 hG Set.univ (DeltaS S.toDomSeq U (Wf S U) f) =
                  DeltaS S.toDomSeq U (Wf S U) (piF0 hG Set.univ f)) ∧
                ∀ q (hq : (toDomainsDirichlet S hM hR hD).InD q),
                  let T := cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM
                  (∀ y ∈ detB T.toDomSeq, ∀ x Z,
                    ‖Ad (Wf T U y x) Z‖ ≤ 2 * ‖Z‖ ∧ ‖Ad (Wf T U y x)⁻¹ Z‖ ≤ 2 * ‖Z‖) ∧
                  (∀ f, piF0 hG Set.univ (DeltaS T.toDomSeq U (Wf T U) f) =
                    DeltaS T.toDomSeq U (Wf T U) (piF0 hG Set.univ f)) := by
  obtain ⟨c, hc, hWf⟩ := Wf_bounds_dirichlet h₀ hh₀ G hGc (NeZero.pos N)
  let a_w := c / (2 * (L : ℝ) ^ 5)
  have hL₁ : (1 : ℝ) ≤ L := by exact_mod_cast (show 1 ≤ L by omega)
  have hL₅ := one_le_pow₀ hL₁ (n := 5)
  have ha_w : 0 < a_w := div_pos hc (by linarith only [hL₅])
  refine ⟨a_w, ha_w, ?_⟩
  intro S hSL hS hM hR e m' hme heM hRM hn ΩD hD hwide U₀ α₀ hα₀ hU₀ hreg
    A hAc α₁ hα₁ hA U hUg hU hSmall
  let D := S.ef ⁻¹' ΩD
  let A₀ := truncD S D A
  have hA₀c (μ : Fin 4) (x : Site (SequenceAverages.N0 S)) : A₀ μ x ∈ G.lieC := by
    change truncD S D A μ x ∈ G.lieC
    by_cases hx : x ∈ nearD S D
    · rw [truncD_of_mem hx]
      exact hAc μ x hx
    · rw [truncD_of_not_mem hx]
      exact CoreLean.GaugeGroup.lie_subset_lieC G.zero_mem_lie
  have hα₀' : (S.L : ℝ) ^ S.mM * α₀ ≤ a_w := le_trans (le_add_of_nonneg_right hα₁) hSmall
  have hα₁' : α₁ ≤ a_w := le_trans (le_add_of_nonneg_left (by positivity)) hSmall
  have ha_w_mul : (L : ℝ) ^ 5 * a_w = c / 2 := by
    have hL₅' : (L : ℝ) ^ 5 ≠ 0 := by linarith only [hL₅]
    dsimp only [a_w]
    field_simp
  have hα₀mul : (S.L : ℝ) ^ 5 * (S.L : ℝ) ^ S.mM * α₀ ≤ c := by
    rw [mul_assoc, hSL]
    have h := mul_le_mul_of_nonneg_left hα₀' (show (0 : ℝ) ≤ (L : ℝ) ^ 5 by positivity)
    rw [hSL, ha_w_mul] at h
    linarith only [h, hc]
  have hα₁mul : α₁ * S.L < c := by
    have hLle : (L : ℝ) ≤ (L : ℝ) ^ 5 := by
      simpa only [pow_one] using pow_le_pow_right₀ hL₁ (show 1 ≤ 5 by norm_num)
    rw [hSL, mul_comm]
    calc
      _ ≤ (L : ℝ) * a_w := mul_le_mul_of_nonneg_left hα₁' (zero_le_one.trans hL₁)
      _ ≤ (L : ℝ) ^ 5 * a_w := mul_le_mul_of_nonneg_right hLle ha_w.le
      _ < c := by rw [ha_w_mul]; linarith only [hc]
  have hVal (i : ℕ) (μ : Fin 4) (x : Site (SequenceAverages.N0 S))
      (hi : S.ef x ∈ S.Ω i) (hi' : S.ef (x + unit _ μ) ∈ S.Ω i)
      (hx : S.ef x ∈ ΩD) (hx' : S.ef (x + unit _ μ) ∈ ΩD) :
      (S.L : ℝ) ^ i * ‖A₀ μ x‖ ≤ α₁ :=
    (regCovField_truncD G hU₀ hα₁ hwide hA).value i μ x (Set.mem_univ x) hi hi'
  have hAgree (μ : Fin 4) (x : Site (SequenceAverages.N0 S)) (hx : S.ef x ∈ ΩD)
      (hx' : S.ef (x + unit _ μ) ∈ ΩD) : U μ x = AverageHolo.moveC U₀ A₀ μ x := by
    have hnear : x ∈ nearD S D := mem_nearD_of_mem hx
    change U μ x = expU (Complex.I • truncD S D A μ x) * U₀ μ x
    rw [truncD_of_mem hnear]
    exact hU μ x hnear
  obtain ⟨hWS, hWT⟩ := hWf S hS hRM hn (AverageHolo.carrier_le_complexified G hGc hconn)
    hwide U₀ α₀ hα₀ hreg hU₀ hα₀mul A₀ hA₀c α₁ hα₁ hVal hα₁mul U hAgree
  refine ⟨fun y hy x => (hWS y hy x).2, ?_, ?_⟩
  · exact DeltaS_comm_pi S hG U (Wf S U) (fun μ x => proj_Ad hG (hUg μ x))
      (fun y hy x _ => proj_Ad hG (hWS y hy x).1)
  · intro q hq
    dsimp only
    let T := cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM
    have hw := hWT hM hR hme heM hD hq
    refine ⟨fun y hy x => (hw y hy x).2, ?_⟩
    exact DeltaS_comm_pi T hG U (Wf T U) (fun μ x => proj_Ad hG (hUg μ x))
      (fun y hy x _ => proj_Ad hG (hw y hy x).1)

end WalkLocal
end CoreLean
