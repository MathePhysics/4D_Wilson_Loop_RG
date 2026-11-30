/-
`thm:walks` of BALABAN_CORE.tex for the concrete operator `G'` (`SequenceOperators.Gp`) with the torus as the Dirichlet
domain: by `Gp_eq`, `G' = a₀²πG'_fine`, and `G'_fine = (Δ'_𝖺)^{-1}` of the fine model, whose walk expansion is
`walks_wide`.

* `cinv_one`, `piD_univ`, `Gp'_univ`: the compressed inverse for the Dirichlet domain the torus is the inverse;
* `inverse_toCLM_apply`: the inverse of the continuous linear map `DeltaC` acts as the inverse of `DeltaS`;
* `Gp_walks`: `G'f = a₀²π((Σ walk terms)f)`.
-/
import CoreLean.WalkSmallThm

open Set
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace WalkLocal

open Lattices SmallFieldBlocks SmallFieldDecay SFBounds WalkBridge PartitionUnity WalksG CompressedInverse

variable {N : ℕ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

lemma cinv_one {V : Type*} [AddCommGroup V] [Module ℂ V] (T : Module.End ℂ V) : cinv 1 T = Ring.inverse T := by
  unfold cinv ckern; simp

lemma piD_univ {n : ℕ} [NeZero n] : piD (N := N) (n := n) Set.univ = 1 := by
  refine LinearMap.ext fun f => funext fun x => ?_
  simp [piD_apply]

/-- **`G'` of the fine model for the Dirichlet domain the torus is `(Δ'_𝖺)^{-1}`.** -/
lemma Gp'_univ {n : ℕ} [NeZero n] (S : Blocks.DomSeq n) (U : Config N n) (W : Site n → Site n → (Matrix (Fin N) (Fin N) ℂ)ˣ) :
    Gp' S U W Set.univ = Ring.inverse (DeltaS S U W) := by
  unfold Gp'; rw [piD_univ, cinv_one]

/-- The inverse of `DeltaC` acts as the inverse of `DeltaS`, when `DeltaC` is invertible. -/
lemma inverse_toCLM_apply (S : SeqDom) (U : Config N (SequenceAverages.N0 S)) (hu : IsUnit (DeltaC S U))
    (f : Site (SequenceAverages.N0 S) → Mat) :
    Ring.inverse (DeltaC S U) f = Ring.inverse (DeltaS S.toDomSeq U (Wf S U)) f := by
  have hT : IsUnit (DeltaS S.toDomSeq U (Wf S U)) := hu.map ContinuousLinearMap.toLinearMapRingHom
  have h1 : DeltaS S.toDomSeq U (Wf S U) (Ring.inverse (DeltaC S U) f) = f := by
    have := congrArg (fun T : _ →L[ℂ] _ => T f) (Ring.mul_inverse_cancel _ hu)
    simp only [ContinuousLinearMap.mul_apply, ContinuousLinearMap.one_apply] at this
    exact this
  have h2 : DeltaS S.toDomSeq U (Wf S U) (Ring.inverse (DeltaS S.toDomSeq U (Wf S U)) f) = f :=
    LinearMap.congr_fun (Ring.mul_inverse_cancel _ hT) f
  obtain ⟨w, hw⟩ := hT
  have hinj : Function.Injective (DeltaS S.toDomSeq U (Wf S U)) := by
    rw [← hw]; exact (Module.End.isUnit_iff _).1 w.isUnit |>.1
  exact hinj (h1.trans h2.symm)

set_option maxHeartbeats 12800000 in
/-- **`thm:walks` for the concrete `G'` (Dirichlet domain the torus)**: under the hypotheses of `walks_wide`, for a gauge
field `U₀` with values in `G` and transports `W_𝐔` in `G^c` on the blocks (`lem:block-average-transports`),
`G'f = a₀²π((Σ_n Σ_{q₀} Σ_{walks} walk term)f)`. -/
theorem Gp_walks [NeZero N] (G : GaugeGroup N) (hGc : IsClosed G.mats) (hG : G.LieInput) (hN : 1 ≤ N)
    (hconn : IsConnected (G.carrier : Set (Matrix (Fin N) (Fin N) ℂ)ˣ)) (L : ℕ) (hL : 3 ≤ L) :
    ∃ m0 : ℕ, 2 ≤ m0 ∧ ∃ a : ℝ, 0 < a ∧ ∃ mw : ℕ, ∃ C1 C2 : ℝ,
      ∀ (S : SeqDom) (hM : 12 ≤ S.L ^ S.mM) (hR : 12 * S.L ≤ S.R) {e m' : ℕ} (hme : m' + 1 ≤ e)
        (heM : e + 1 ≤ S.mM), S.L = L → 3 ≤ S.mM → mw ≤ S.mM → 10 * S.L ^ S.mM < S.L ^ S.mT → 2 ≤ e → m0 ≤ m' →
        21 * L ≤ S.L ^ (e - m') → 21 * (S.L : ℝ) * (S.L : ℝ) ^ S.mM ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ) →
        ∀ (U0 : Config N (SequenceAverages.N0 S)) (α₀ : ℝ), 0 ≤ α₀ → (S.toDomSeq).RegWide G S.mM U0 α₀ Set.univ →
        (∀ μ x, U0 μ x ∈ G.carrier) →
        ∀ (A'' : Fin 4 → Site (SequenceAverages.N0 S) → Mat), (∀ μ x, A'' μ x ∈ G.lieC) → ∀ α₁ : ℝ, 0 ≤ α₁ →
        (∀ i μ x, S.ef x ∈ S.Ω i → S.ef (x + unit _ μ) ∈ S.Ω i → (S.L : ℝ) ^ i * ‖A'' μ x‖ ≤ α₁) →
        (∀ i μ ν x, S.ef x ∈ S.Ω i → S.ef (x + unit _ μ) ∈ S.Ω i → S.ef (x + unit _ ν) ∈ S.Ω i →
          S.ef (x + unit _ μ + unit _ ν) ∈ S.Ω i →
          ((S.L : ℝ) ^ i) ^ 2 * ‖Ad (U0 μ x) (A'' ν (x + unit _ μ)) - A'' ν x‖ ≤ α₁) →
        ∀ U : Config N (SequenceAverages.N0 S), (∀ μ x, U μ x = expU (Complex.I • A'' μ x) * U0 μ x) →
        (∀ y ∈ detB S.toDomSeq, ∀ x ∈ Blk S.toDomSeq ((S.toDomSeq).sc y) y, Wf S U y x ∈ G.complexified) →
        20 * (S.L : ℝ) ^ (S.mM + 3) * α₀ + (S.L : ℝ) ^ 2 * α₁ ≤ 1 / 32 →
        18 * (S.L : ℝ) ^ 2 * (20 * (S.L : ℝ) ^ (S.mM + 3) * α₀ + (S.L : ℝ) ^ 2 * α₁) ≤ a →
        (S.toContSeq).r1 (7 / 16) (dsf0 S) ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ) →
          ∀ f : Site (SequenceAverages.N0 S) → Mat,
            SequenceOperators.Gp S hG (fun _ => True) (fun W => LogM (W : Mat)) U 1 Set.univ f =
              (((SequenceAverages.a0 S : ℝ) : ℂ) ^ 2) • SequenceOperators.piF0 hG Set.univ
                ((∑' n : ℕ, ∑ q₀, ∑ g : Fin n → (WalkBridge.toScales S hM hR).Idx,
                  walkTerm (DeltaC S U) (fun q => hC (hW S hM hR q)) (GC hM hR hme heM U) q₀ (List.ofFn g)) f) := by
  obtain ⟨m0, hm0, a, ha, mw, C1, C2, hT⟩ := walks_wide G hGc hG hN hconn L hL
  refine ⟨m0, hm0, a, ha, mw, C1, C2, ?_⟩
  intro S hM hR e m' hme heM hSL hM3 hmw hTor he hm hRe hRM U0 α₀ hα0 hreg hU0G A'' hA''c α₁ hα₁ hA''v hA''d U hU hWc
    hsum hsa hr1 f
  obtain ⟨h1, h2, -⟩ := hT S hM hR hme heM hSL hM3 hmw hTor he hm hRe hRM U0 α₀ hα0 hreg A'' hA''c α₁ hα₁ hA''v hA''d
    U hU hsum hsa hr1
  have hGG := AverageHolo.carrier_le_complexified G hGc hconn
  have hUc : ∀ μ x, U μ x ∈ G.complexified := fun μ x => by
    rw [hU μ x]
    exact G.complexified.mul_mem (Subgroup.subset_closure ⟨A'' μ x, hA''c μ x, rfl⟩) (hGG (hU0G μ x))
  have hcomm := DeltaS_comm_pi S hG U (Wf S U) (fun μ x Z => proj_Ad hG (hUc μ x) Z)
    (fun y hy x hx Z => proj_Ad hG (hWc y hy x hx) Z)
  have hT1 : IsUnit (DeltaS S.toDomSeq U (Wf S U)) := h1.map ContinuousLinearMap.toLinearMapRingHom
  have hK : IsUnit (CompressedInverse.ckern (piD Set.univ) (DeltaS S.toDomSeq U (Wf S U))) := by
    unfold CompressedInverse.ckern; rw [piD_univ]; simpa using hT1
  rw [Gp_eq S hG U Set.univ hcomm hK, LinearMap.smul_apply, Module.End.mul_apply, Gp'_univ, ← h2,
    inverse_toCLM_apply S U h1 f]

end WalkLocal
end CoreLean

end
