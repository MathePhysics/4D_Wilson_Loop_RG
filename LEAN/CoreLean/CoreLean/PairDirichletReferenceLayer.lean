module

public import CoreLean.PairDirichletG1Layer
public import CoreLean.BlockFormWideDirichlet

@[expose] public section

/-! The real reference block for the retained layer inverse. -/

namespace CoreLean.WalkLocal

open Lattices SeqDom SequenceAverages SequenceIndex SequenceOperators
  ConcretePairing PairConcrete SFBounds BlockFormDirichlet BlockFormDirichlet.LayerBump BlockHolonomies
open scoped Matrix.Norms.L2Operator

noncomputable section

variable {N : ℕ} [NeZero N]
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "logM" => fun W : Matˣ => LogM (W : Mat)
-- Use the real energy identity on the same compressed inverse as the layer block.
/-- The reference block at a real gauge field preserves the real Lie
algebra and satisfies the physical coercivity bound with uniform
constants. -/
theorem retained_layer_reference_of_gauge (G : GaugeGroup N) (hGc : IsClosed G.mats)
    (hG : G.LieInput) (hconn : IsConnected (G.carrier : Set Matˣ))
    (L : ℕ) (hL : 3 ≤ L) (c_f : ℝ) (hc_f : 0 < c_f) :
    ∃ mW mSf : ℕ, ∃ a c_b γ_b : ℝ,
      0 < a ∧ 0 < c_b ∧ c_b ≤ c_f ∧ 0 < γ_b ∧ γ_b ≤ 1 ∧
      ∀ S : SeqDom, S.L = L → 21 * S.L ≤ S.R → 4 * S.L ≤ S.R * S.L ^ S.mM →
      (∀ l, 4 * hS S + 4 ≤ MultiscaleAverages.nn (hS S) S.mT S.k l) →
      ∀ (U : Config N (SequenceAverages.N0 S)), LatticeKappa.IsGField G U →
      ∀ α : ℝ, 0 ≤ α → S.toDomSeq.RegWide G S.mM U α Set.univ →
        (S.L : ℝ) ^ S.mM * α ≤ a →
      ((mW ≤ S.mM ∧ 10 * S.L ^ S.mM < S.L ^ S.mT) ∨
        (mSf ≤ S.mM ∧ ∃ u : Site (SequenceAverages.N0 S) → Matˣ,
          (∀ x, u x ∈ G.carrier) ∧ U = (RelativeAverage.oneC (N := N)).gauge u)) →
      ∀ εp : ℝ, 0 ≤ εp → εp ≤ c_b →
        (∀ j ≤ S.k, PlaqBoundHS U ((S.toDomSeq).Ω j)
          (εp * (a0 S / sp S.L S.k j) ^ 2)) →
      ∀ ΩD : Set (Tor (ellT S.L S.mT)),
        (∀ z ∈ S.Ω 1, ∀ x, dist x z ≤ 2 * sp S.L S.k 1 → x ∈ ΩD) →
        RetainedPropagatorInvertible hG ΩD U →
      let Q := Qseq S (fun _ => True) logM U
      let Qs := QseqStar S (fun _ => True) logM U
      let F := GsD S hG (fun _ => True) logM U 1 (S.ef ⁻¹' ΩD) (aC_ne S)
      ∀ ν : retainedLayerBonds S ΩD → Mat, (∀ c, ν c ∈ G.lie) →
        (∀ c : retainedLayerBonds S ΩD, Q (F (Qs (extendLayerData S ν))) c.val ∈ G.lie) ∧
        γ_b * (∑ c : retainedLayerBonds S ΩD, c.val.ac ^ 6 * hs2 (ν c)) ≤
          (pairLB S N (extendLayerData S ν) (Q (F (Qs (extendLayerData S ν))))).re := by
  obtain ⟨mW, mSf, a, δ, γ, ha, hδ, hδf, hγ, hγ₁, hPos⟩ :=
    block_form_dirichlet_gauge G hGc hG hconn L hL c_f hc_f
  obtain ⟨δW, hδW, hW⟩ := Wf_mem_G_of_scaled_plaquettes ((L - 1) / 2) (by omega) G hGc
  obtain ⟨δQ, hδQ, hQ⟩ := Qseq_mem_lie_of_plaquettes_uniform G hGc hG L hL
  let δ' := min δ (min (δW / (L : ℝ)^2) δQ)
  have hL₀ : (0 : ℝ) < L := Nat.cast_pos.mpr (by omega)
  refine ⟨mW, mSf, a, δ', γ, ha, lt_min hδ (lt_min (by positivity) hδQ),
    (min_le_left _ _).trans hδf, hγ, hγ₁, ?_⟩
  intro S hSL hR hRM hn U hU α hα hReg hSmall hRegime εp hε hε' hP ΩD hMargin hUnit
    Q Qs F ν hν
  have hRM₂ : 2 * (S.L : ℝ) ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ) := by
    exact_mod_cast (show 2 * S.L ≤ S.R * S.L ^ S.mM by omega)
  have hεW : εp * (S.L : ℝ)^2 ≤ δW := by
    rw [hSL]
    exact (le_div_iff₀ (pow_pos hL₀ _)).mp (hε'.trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hTransport := hW S (by simp [hS, hSL]) hRM₂ hn U hU εp hε hεW hP
  have hReal := hQ S hSL hRM hn U hU hε
    (hε'.trans ((min_le_right _ _).trans (min_le_right _ _))) hP
  let d : Data S N := ⟨fun _ => True, logM, U, 0, 1, S.ef ⁻¹' ΩD⟩
  have hEnergy := retained_vector_energy_real S hG d rfl rfl hU hUnit.1 hUnit.2.1
    (fun y hy x _ => G.unitary _ (hTransport y hy x)) hReal
  have hGreen := GsD_mem_lie_of_pair_real S hG d hUnit.2.2 hEnergy
  have hν' (p : LBond S) : extendLayerData S ν p ∈ G.lie :=
    extendLayerData_mem_lie S ν hν p
  have hSolution := block_solution_mem_lie S hG d (fun A _ => hReal A)
    hGreen (extendLayerData S ν) hν'
  exact ⟨fun p => hReal _ hSolution p.val,
    hPos S hSL hR hRM U hU α hα hReg hSmall hRegime εp hε
      (hε'.trans (min_le_left _ _)) hP ΩD hMargin ν hν⟩

end

end CoreLean.WalkLocal
