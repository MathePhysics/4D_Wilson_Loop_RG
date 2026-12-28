module

public import CoreLean.WilsonLoop.Core.Collection
public import CoreLean.WilsonLoop.Core.EffectiveAction
public import CoreLean.WilsonLoop.Core.LabelNoLargeFields

@[expose] public section

/-!
# The effective action of the term without large-field regions

Core (`BALABAN_CORE.tex`), proof of `lem:collected-terms`(iii): for the label with `Ω_j = Λ_j = 𝕋` for all `j ≤ n` the effective action of a term is

`C - g_n⁻² A(U) + Σ_j (Σ_z 𝐄^{(j)}(U, z) + 𝐄^{(j)}_c(U, z)) - (β_j + β^c_j) A(U) + Σ_{j : m_j > n} Σ_{X ∈ 𝐃_j} (𝐑^{(j)}(X, U) - 𝐑^{(j)}(X, 1))`;

there are no boundary terms and no relic terms (`TermAction.eval_add_relicPart_of_noLargeFields`).
-/

open Finset
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open Cubes

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} {C : CubeSystem}

/-! ### The regions of a label without large fields -/

namespace Label.NoLargeFields

variable {n : ℕ} {ℓ : Label C n} (h : ℓ.NoLargeFields)
include h

/-- Without large-field regions `Λ_j^{∼-1} = 𝕋`. -/
theorem innerΛ_eq_univ {j : ℕ} (hj : j ≤ n) (hk : j ≤ C.k) : ℓ.innerΛ j hk = univ := by
  have h1 : (C.r j hk).inner (univ : Finset (Site C.size)) = univ := by ext c; simp only [CubeGrid.mem_inner, subset_univ, mem_univ]
  have h2 : shrink 1 (univ : Finset (C.r j hk).Idx) = univ := by ext c; simp only [mem_shrink, mem_univ, implies_true]
  rw [Label.innerΛ, h.Λ_eq_univ hj, CubeGrid.shrinkSites, h1, h2, CubeGrid.unionSites_univ]

/-- Without large-field regions there are no boundary terms. -/
theorem boundaryDomains_eq_empty (j : Fin n) : ℓ.boundaryDomains j = ∅ := by
  have h1 : ℓ.enlargedZ (j + 1) (ℓ.succ_le_k j) = ∅ := by rw [← ℓ.compl_innerΛ, h.innerΛ_eq_univ j.isLt, compl_univ]
  refine filter_eq_empty_iff.2 fun X _ hX => hX.2 ?_
  rw [h1]
  exact disjoint_empty_right _

end Label.NoLargeFields

/-! ### The effective action -/

namespace TermAction

variable {P : Type*} {T : TermAction N C P} {D : DensityCouplings N C} {n : ℕ} {ℓ : Label C n} {R : CollectionRadii}

omit [NeZero N] in
/-- The domains of the `𝐑`-part without large-field regions: all domains if `m_j > n`, and none otherwise. -/
theorem rDomains_of_noLargeFields (h : ℓ.NoLargeFields) (hR : T.IsCollection ℓ R) (j : Fin n) :
    T.rDomains ℓ j = if n < R.collectScale C (j + 1) then domains (C.pi (j + 1) (ℓ.succ_le_k j)).num else ∅ := by
  classical
  rw [T.rDomains_eq hR]
  split_ifs with hj
  · refine filter_eq_self.2 fun X _ => ⟨?_, Label.not_isCollected_of_lt hj⟩
    rw [h.innerΛ_eq_univ j.isLt]
    exact subset_univ _
  · refine filter_eq_empty_iff.2 fun X hX hX' => hX'.2 ⟨not_lt.1 hj, ?_⟩
    rw [h.Ω_eq_univ (not_lt.1 hj)]
    obtain ⟨x, hx⟩ := Label.collectSites_nonempty (ℓ := ℓ) (not_lt.1 hj) (mem_domains.1 hX).nonempty
    exact fun hd => disjoint_left.1 hd hx (mem_univ x)

variable (T D ℓ R) in
/-- **The action of the term without large-field regions** up to a constant: `-g_n⁻² A(U)`, the sums of the regular terms with the counterterms, and the
sums of the `𝐑`-terms of the scales `j` with `m_j > n` (Core, proof of `lem:collected-terms`(iii)). -/
def trivialAction (a : ℂ) (hG : G.LieInput) (U : Config N C.size) : ℂ :=
  -(((D.coupling n ^ 2)⁻¹ : ℝ) : ℂ) * weightedAction (fun _ => 1) U +
    ∑ j : Fin n, (∑ z, ((D.E (j + 1) (ℓ.succ_le_k j)).sumIn a hG univ U z + (D.Ec (j + 1) (ℓ.succ_le_k j)).sumIn a hG univ U z) -
      ((D.β (j + 1) + D.βc (j + 1) : ℝ) : ℂ) * weightedAction (fun _ => 1) U) +
    ∑ j : Fin n, (if n < R.collectScale C (j + 1) then ∑ X ∈ domains (C.pi (j + 1) (ℓ.succ_le_k j)).num,
      T.R (j + 1) (ℓ.succ_le_k j) X (PairOn.ofCurrent a hG _ U) else 0)

/-- **The effective action of a term without large-field regions** (Core, proof of `lem:collected-terms`(iii)): up to a constant it is
`-g_n⁻² A(U)`, the sums of the regular terms with the counterterms, and the sums of the `𝐑`-terms of the scales `j` with `m_j > n`. -/
theorem eval_add_relicPart_of_noLargeFields (h : ℓ.NoLargeFields) (hR : T.IsCollection ℓ R)
    (hφ : ∀ j (hj : j ≤ C.k), 1 ≤ j → j ≤ n → ℓ.IsCutoff j hj (T.cutoff j)) (a : ℂ) (hG : G.LieInput) :
    ∃ K : ℂ, ∀ (U : Config N C.size) (F : ScaleForms N C.size) (p : P) (b : ScaleForms N C.size),
      T.eval D ℓ a hG U F p b + T.relicPart ℓ a hG U F p b = T.trivialAction D ℓ R a hG U + K := by
  have hφ1 : ∀ j : Fin n, T.cutoff (j + 1) = fun _ => 1 := fun j => funext fun x =>
    (hφ (j + 1) (ℓ.succ_le_k j) (Nat.succ_pos _) j.isLt).eq_one x (by rw [h.innerΛ_eq_univ j.isLt]; exact mem_univ x)
  have hg : invCouplingSq D.coupling T.cutoff n = (D.coupling n ^ 2)⁻¹ • fun _ => (1 : ℝ) := funext fun x =>
    (invCouplingSq_of_forall_eq_one _ _ _ fun j hj => congrFun (hφ1 ⟨j, mem_range.1 hj⟩) x).trans (mul_one _).symm
  refine ⟨-(∑ j : Fin n, ∑ z, ((D.E (j + 1) (ℓ.succ_le_k j)).sumIn a hG univ 1 z + (D.Ec (j + 1) (ℓ.succ_le_k j)).sumIn a hG univ 1 z)) -
    (∑ j : Fin n, if n < R.collectScale C (j + 1) then ∑ X ∈ domains (C.pi (j + 1) (ℓ.succ_le_k j)).num,
      T.R (j + 1) (ℓ.succ_le_k j) X (PairOn.ofCurrent a hG _ 1) else 0) - T.const, fun U F p b => ?_⟩
  have hreg : T.regularPart D ℓ a hG U =
      ∑ j : Fin n, (∑ z, ((D.E (j + 1) (ℓ.succ_le_k j)).sumIn a hG univ U z + (D.Ec (j + 1) (ℓ.succ_le_k j)).sumIn a hG univ U z) -
        ((D.β (j + 1) + D.βc (j + 1) : ℝ) : ℂ) * weightedAction (fun _ => 1) U) -
      ∑ j : Fin n, ∑ z, ((D.E (j + 1) (ℓ.succ_le_k j)).sumIn a hG univ 1 z + (D.Ec (j + 1) (ℓ.succ_le_k j)).sumIn a hG univ 1 z) := by
    rw [← sum_sub_distrib]
    refine sum_congr rfl fun j _ => ?_
    have e : (C.cells (j + 1) (ℓ.succ_le_k j)).pointsIn (ℓ.innerΛ (j + 1) (ℓ.succ_le_k j)) = univ := by
      rw [h.innerΛ_eq_univ j.isLt]
      ext z
      simp only [CubeGrid.mem_pointsIn, mem_univ]
    rw [e, h.Λ_eq_univ j.isLt, hφ1 j, sub_right_comm, ← sum_sub_distrib]
    exact congrArg (· - _) (sum_congr rfl fun z _ => by ring)
  have hr : T.rPart ℓ a hG U = (∑ j : Fin n, if n < R.collectScale C (j + 1) then ∑ X ∈ domains (C.pi (j + 1) (ℓ.succ_le_k j)).num,
        T.R (j + 1) (ℓ.succ_le_k j) X (PairOn.ofCurrent a hG _ U) else 0) -
      ∑ j : Fin n, if n < R.collectScale C (j + 1) then ∑ X ∈ domains (C.pi (j + 1) (ℓ.succ_le_k j)).num,
        T.R (j + 1) (ℓ.succ_le_k j) X (PairOn.ofCurrent a hG _ 1) else 0 := by
    rw [← sum_sub_distrib]
    refine sum_congr rfl fun j _ => ?_
    rw [rDomains_of_noLargeFields h hR j]
    split_ifs
    · exact sum_sub_distrib _ _
    · rw [sum_empty, sub_zero]
  have hb : T.boundaryPart ℓ a hG U F p b = 0 := sum_eq_zero fun j _ => by rw [h.boundaryDomains_eq_empty j, sum_empty]
  have hrel : T.relicPart ℓ a hG U F p b = 0 := by
    exact sum_eq_zero fun r _ => absurd (h.relics_eq_empty ▸ r.2 : (r : ℕ × Finset (Site C.size)) ∈ (∅ : Finset _)) (notMem_empty _)
  rw [eval, trivialAction, hreg, hr, hb, hrel, hg, weightedAction_smul]
  ring

end TermAction

end CoreLean.WilsonLoop
