module

public import CoreLean.WalkTA7a
public import CoreLean.WalkTA2
public import CoreLean.WalkW2Local
public import CoreLean.WalkW2Cov
public import CoreLean.WalkUnitsL2TT

@[expose] public section

/-! # Locality and complex covariance of the transposed walk terms

BALABAN_CORE.tex, l. 9826 ((W2) of the second statement of `lem:scalar-walk-expansion`). The transposed walk term
`G'^T_ω` reads the configuration on the fifth enlargements of the cubes of the walk
(`scalar_dirichlet_walk_transpose_local_on_cubes`), and its input only through `h_{□₀}g`; the difference `D^*_{𝐔,μ}k`
at the support of `h_{□₀}` reads the bonds of `□̃₀⁵` (`cutoff_bonds_tcube`). These lie in `X(ω)`, so the term depends on
the quadruple on `X(ω)` only (`transposed_local`). The walk term is covariant under complex gauge transformations
(`walkTerm_cov_complex`); the pairing is invariant (`P0_AdL0`), so the transposed term is covariant
(`walkT_cov_complex`), and so is `D^*` (`Dbw_gauge`), hence the term `k ↦ (0, a₀G'^T_ωD^*k, 0)` (`transposed_cov`). -/

namespace CoreLean.WalkFamilies

open Lattices SeqDom SequenceAverages WalkBridge WalkLocal PartitionUnity SFBounds SmallFieldDecay SmallFieldBlocks
  CompressedInverse
open scoped Matrix.Norms.L2Operator

variable {N : ℕ} [NeZero N] {S : SeqDom} {hM : 12 ≤ S.L ^ S.mM} {hR : 12 * S.L ≤ S.R}

local notation "Fine" => Site (SequenceAverages.N0 S)
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

omit [NeZero N] in
/-- The fifth enlargement of a cube of the walk lies in `X` of the reversed walk. -/
lemma tcube5_sub_Xrev {ΩD : Set (Tor (ellT S.L S.mT))} {hD : GridDirichlet S hM hR ΩD} [Fact (SFBounds.WideDom S (S.ef ⁻¹' ΩD))] {RW : ℕ}
    (q : Cube S hM hR) (l : List (Cube S hM hR)) (hq) (hc) {z : Cube S hM hR} (hz : z ∈ q :: l) :
    tcube S z.1 (cubeC hM hR (q := z)) 5 ⊆ (scalarWalkRev hD RW Fact.out q l hq hc).X := by
  intro x hx
  simp only [RWalk.X, Set.mem_iUnion]
  refine ⟨(z, 0), List.mem_reverse.2 (List.mem_map_of_mem (f := fun c => (c, 0)) hz), ?_⟩
  have := sM_pos (S := S) z.1
  have h5 : dist (S.ef x) (cubeC hM hR (q := z)) ≤ (((5 : ℕ) : ℝ) + 1) * sM S z.1 := hx
  show dist (S.ef x) (cubeC hM hR (q := z)) ≤ (((0 + 9 : ℕ) : ℝ) + 1) * sM S z.1
  push_cast at h5 ⊢; linarith

variable {e m' : ℕ} (hme : m' + 1 ≤ e) (heM : e + 1 ≤ S.mM)

omit [NeZero N] in
/-- The transposed walk term reads its input through the cutoff of its first cube only. -/
lemma walkT_congr_input {ΩD : Set (Tor (ellT S.L S.mT))} (hD : GridDirichlet S hM hR ΩD)
    (U : Config N (SequenceAverages.N0 S)) (q : Cube S hM hR) (l : List (Cube S hM hR)) {g g' : Fine → Mat}
    (h : hCDir (N := N) S hM hR hD q g = hCDir (N := N) S hM hR hD q g') :
    scalarDirichletWalkTLinear hM hR hme heM hD U q l g = scalarDirichletWalkTLinear hM hR hme heM hD U q l g' := by
  unfold scalarDirichletWalkTLinear
  simp only [LinearMap.smul_apply, mul_apply_eq_comp]
  rw [h]

/-- **(W2) locality of the transposed walk terms**: `G'^T_ωD^*_{𝐔,μ}` depends on the quadruple on `X(ω)` only. -/
theorem transposed_local {ΩD : Set (Tor (ellT S.L S.mT))} (hD : GridDirichlet S hM hR ΩD) [Fact (SFBounds.WideDom S (S.ef ⁻¹' ΩD))] (hM₃ : 3 ≤ S.mM)
    (hm : 2 ≤ m') (he : 2 ≤ e) (hR₀ : 21 * S.L ≤ S.L ^ (e - m')) (RW : ℕ) (q : Cube S hM hR)
    (l : List (Cube S hM hR)) (hq) (hc) (μ : Fin 4) (Φ Φ' : Quad S N)
    (h : Φ.EqOn Φ' (scalarWalkRev hD RW Fact.out q l hq hc).X) :
    scalarDirichletWalkTLinear hM hR hme heM hD Φ.U q l * DbwL S Φ.U μ =
      scalarDirichletWalkTLinear hM hR hme heM hD Φ'.U q l * DbwL S Φ'.U μ := by
  have hUV : ∀ z ∈ q :: l, ∀ μ x, x ∈ tcube S z.1 (cubeC hM hR (q := z)) 5 →
      x + unit _ μ ∈ tcube S z.1 (cubeC hM hR (q := z)) 5 → Φ.U μ x = Φ'.U μ x := fun z hz μ x h1 h2 =>
    (h.2.1 μ x (tcube5_sub_Xrev q l hq hc hz h1) (tcube5_sub_Xrev q l hq hc hz h2)).1
  have hW : scalarDirichletWalkT hM hR hme heM hD Φ.U q l = scalarDirichletWalkT hM hR hme heM hD Φ'.U q l :=
    scalar_dirichlet_walk_transpose_local_on_cubes hM hR hme heM hD Φ.U Φ'.U hM₃ hm he hR₀ Fact.out q l hUV
  apply LinearMap.ext
  intro k
  rw [mul_apply_eq_comp, mul_apply_eq_comp, scalar_dirichlet_walkT_linear_apply, hW,
    ← scalar_dirichlet_walkT_linear_apply]
  apply walkT_congr_input hme heM hD
  funext x
  change (hWDir S hM hR hD q x : ℂ) • DbwL S Φ.U μ k x = (hWDir S hM hR hD q x : ℂ) • DbwL S Φ'.U μ k x
  by_cases h0 : hWDir S hM hR hD q x = 0
  · rw [h0, Complex.ofReal_zero, zero_smul, zero_smul]
  · have hq' : q ∈ q :: l := List.mem_cons_self
    have hx := cutoff_bonds_tcube hM hR hD hM₃ q h0 (p := x) (by rw [dinf_self'' S]; omega)
    have hxp := cutoff_bonds_tcube hM hR hD hM₃ q h0 (dinf_add_unit x μ)
    have hxm := cutoff_bonds_tcube hM hR hD hM₃ q h0 (dinf_sub_unit x μ)
    rw [DbwL_apply, DbwL_apply]
    exact congrArg (fun t => (hWDir S hM hR hD q x : ℂ) • t) (Dd_local_at false Φ.U Φ'.U μ k x
      (hUV q hq' μ x hx hxp) (hUV q hq' μ (x - unit _ μ) hxm (by rw [sub_add_cancel]; exact hx)))

/-- **The transposed walk terms are covariant under complex gauge transformations**, given the cone conditions at the
configuration and at its transform near the cubes of the walk. -/
theorem walkT_cov_complex {ΩD : Set (Tor (ellT S.L S.mT))} (hD : GridDirichlet S hM hR ΩD)
    (U : Config N (SequenceAverages.N0 S))
    (u : Site (SequenceAverages.N0 S) → (Matrix (Fin N) (Fin N) ℂ)ˣ) (hM₃ : 3 ≤ S.mM) (he : 2 ≤ e)
    (hn2 : ∀ l, 4 * SequenceAverages.hS S + 2 ≤ MultiscaleAverages.nn (SequenceAverages.hS S) S.mT S.k l)
    (q : Cube S hM hR) (l : List (Cube S hM hR))
    (hIn : ∀ z ∈ q :: l, (toDomainsDirichlet S hM hR hD).InD z)
    (hcone : ∀ z ∈ q :: l, ConeHyp (hM := hM) (hR := hR) z U ∧ ConeHyp (hM := hM) (hR := hR) z (U.gauge u)) :
    scalarDirichletWalkTLinear hM hR hme heM hD (U.gauge u) q l * SFCov.AdL0 S u =
      SFCov.AdL0 S u * scalarDirichletWalkTLinear hM hR hme heM hD U q l := by
  let A := SFCov.AdL0 S u
  let A' := SFCov.AdL0 S (fun x => (u x)⁻¹)
  have hcov := walkTerm_cov_complex hM hR hme heM hD U u hM₃ he hn2 q l hIn hcone
  have hAA' : ∀ v, A (A' v) = v := fun v => LinearMap.congr_fun (SFCov.AdL0_mul_inv S u) v
  apply LinearMap.ext
  intro w
  apply sub_eq_zero.1
  refine P0_nondeg.2 _ fun v => ?_
  rw [map_sub, sub_eq_zero, mul_apply_eq_comp, mul_apply_eq_comp, scalar_dirichlet_walkT_linear_apply,
    scalar_dirichlet_walkT_linear_apply,
    ← scalar_dirichlet_walk_transpose_pairing hM hR hme heM hD (U.gauge u) q l v (A w)]
  have h1 : WalksG.walkTerm (DeltaS S.toDomSeq (U.gauge u) (Wf S (U.gauge u))) (hCDir (N := N) S hM hR hD)
      (fun r => cinv (piD (scalarCubeDir (S := S) hM hR hme heM hD r))
        (scalarCubeOp hM hR hme heM hD (U.gauge u) r)) q l v =
      A (WalksG.walkTerm (DeltaS S.toDomSeq U (Wf S U)) (hCDir (N := N) S hM hR hD)
        (fun r => cinv (piD (scalarCubeDir (S := S) hM hR hme heM hD r))
          (scalarCubeOp hM hR hme heM hD U r)) q l (A' v)) := by
    conv_lhs => rw [← hAA' v]
    exact LinearMap.congr_fun hcov (A' v)
  rw [h1, P0_AdL0, scalar_dirichlet_walk_transpose_pairing hM hR hme heM hD U q l (A' v) w,
    ← P0_AdL0 S u (A' v), hAA' v]

/-- The backward difference is covariant under gauge transformations. -/
lemma DbwL_gauge (U : Config N (SequenceAverages.N0 S)) (u : Site (SequenceAverages.N0 S) → (Matrix (Fin N) (Fin N) ℂ)ˣ)
    (μ : Fin 4) : DbwL S (U.gauge u) μ * SFCov.AdL0 S u = SFCov.AdL0 S u * DbwL S U μ := by
  apply LinearMap.ext
  intro k
  funext x
  rw [mul_apply_eq_comp, mul_apply_eq_comp, DbwL_apply]
  change Dbw 1 (U.gauge u) μ (AdF0 u k) x = Ad (u x) (DbwL S U μ k x)
  rw [DbwL_apply]
  exact congrFun (Dbw_gauge 1 U u μ k) x

/-- **(W2) covariance of the transposed walk terms** `k ↦ (0, a₀G'^T_ωD^*_{𝐔,μ}k, 0)`. -/
theorem transposed_cov {ΩD : Set (Tor (ellT S.L S.mT))} (hD : GridDirichlet S hM hR ΩD)
    (U : Config N (SequenceAverages.N0 S))
    (u : Site (SequenceAverages.N0 S) → (Matrix (Fin N) (Fin N) ℂ)ˣ) (hM₃ : 3 ≤ S.mM) (he : 2 ≤ e)
    (hn2 : ∀ l, 4 * SequenceAverages.hS S + 2 ≤ MultiscaleAverages.nn (SequenceAverages.hS S) S.mT S.k l)
    (q : Cube S hM hR) (l : List (Cube S hM hR))
    (hIn : ∀ z ∈ q :: l, (toDomainsDirichlet S hM hR hD).InD z)
    (hcone : ∀ z ∈ q :: l, ConeHyp (hM := hM) (hR := hR) z U ∧ ConeHyp (hM := hM) (hR := hR) z (U.gauge u))
    (c : ℂ) (μ : Fin 4) (k : Fine → Mat) :
    (c • scalarDirichletWalkTLinear hM hR hme heM hD (U.gauge u) q l * DbwL S (U.gauge u) μ)
        ((sourceKind (N := N) (S := S)).act u k) =
      fun x => Ad (u x) ((c • scalarDirichletWalkTLinear hM hR hme heM hD U q l * DbwL S U μ) k x) := by
  have hW := walkT_cov_complex hme heM hD U u hM₃ he hn2 q l hIn hcone
  have hDb := DbwL_gauge U u μ
  have hk : (sourceKind (N := N) (S := S)).act u k = SFCov.AdL0 S u k := rfl
  rw [hk, mul_apply_eq_comp, LinearMap.smul_apply, ← mul_apply_eq_comp (DbwL S (U.gauge u) μ),
    hDb, mul_apply_eq_comp, ← mul_apply_eq_comp (scalarDirichletWalkTLinear hM hR hme heM hD (U.gauge u) q l), hW,
    mul_apply_eq_comp, ← map_smul]
  rfl

end CoreLean.WalkFamilies
