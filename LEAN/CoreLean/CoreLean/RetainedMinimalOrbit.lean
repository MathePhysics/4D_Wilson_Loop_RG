module

public import CoreLean.RetainedMinimalOrbitStatement
public import CoreLean.CurrentPlaquettes
public import CoreLean.RetainedLandauGaugeInitialScale

@[expose] public section

/-! The fine initial case for the minimal-orbit induction. -/

namespace CoreLean.RetainedVariational

open Lattices SeqDom SequenceAverages SequenceIndex SequenceOperators
  RetainedGauge PairConcrete ConcretePairing LatticePaths BlockFormDirichlet LayerBump SFBounds
open scoped Matrix.Norms.L2Operator

noncomputable section

variable {N : ℕ} [NeZero N]
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => Matˣ
local notation "Cfg[" S "]" => Config N (SequenceAverages.N0 S)

/-- At depth zero the prescribed data are the fine links themselves. -/
def retainedInitialConfig (S : SeqDom) (V : LBond (S.truncate 0) → GLN) : Cfg[S.truncate 0] :=
  fun i x => V (initialBond S i x)

theorem retained_initial_layerData (S : SeqDom) (V : LBond (S.truncate 0) → GLN) :
    layerData (S.truncate 0) (retainedInitialConfig S V) = V := by
  funext c
  have hc := truncate_zero_bond_scale S c
  refine (layerData_scale_zero (S := S.truncate 0) (retainedInitialConfig S V) c hc).trans ?_
  apply congrArg V
  change initialBond S c.val.2.2 (crd S 0 c.val.2.1) = c
  apply Subtype.ext
  have hLat : c.val.2.1 ∈ S.TL 0 := by
    have h : c.val.2.1 ∈ S.TL c.scale := c.property.2.1
    simpa only [hc] using h
  exact Prod.ext hc.symm (Prod.ext (ef_crd0 S hLat) rfl)

theorem retained_initial_dataAtLevel (S : SeqDom) (V : LBond (S.truncate 0) → GLN) :
    dataAtLevel (S.truncate 0) V 0 = retainedInitialConfig S V := by
  funext i x
  let c := initialBond S i x
  classical
  change (if hc : SequenceIndex.IsLayerBond (S.truncate 0) (0, S.ef x, i) then V ⟨_, hc⟩ else 1) = V c
  split
  · rfl
  · rename_i hNo
    exact (hNo c.property).elim

theorem retained_initial_dataPlaquette (S : SeqDom) (μ ν : Fin 4) (x : Site (SequenceAverages.N0 S))
    (hμν : μ ≠ ν) : IsDataPlaquette (S.truncate 0) 0 μ ν x := by
  refine ⟨Nat.zero_le _, hμν, ⟨false, false, ?_⟩, fun a b => ?_⟩
  · rw [S.truncate_Ω_of_le le_rfl, S.Ω_zero]
    exact Set.mem_univ _
  · rw [S.truncate_Ω_of_lt (by decide : 0 < 1)]
    exact Set.notMem_empty _

/-- At depth zero each averaging row prescribes its fine bond. -/
theorem retained_initial_critical {G : GaugeGroup N} (hG : G.LieInput) (S : SeqDom) (U : Cfg[S.truncate 0]) :
    CriticalField (S.truncate 0) hG U := by
  intro A _ hQ
  have hA : A = 0 := by
    funext i x
    let c := initialBond S i x
    have h := congrFun hQ c
    rw [Qseq_scale_zero (S.truncate 0) _ _ U A c rfl] at h
    change A i (crd S 0 (S.ef x)) = 0 at h
    rwa [crd_zero_emb S x] at h
  simp [hA, pairForm1]

/-- In the zero truncation the entire configuration is prescribed. Its
current bound follows directly from its prescribed plaquettes. -/
theorem retained_minimal_orbit_initial {G : GaugeGroup N} (hG : G.LieInput)
    (S : SeqDom) (V : LBond (S.truncate 0) → GLN) (hV : ∀ c, V c ∈ G.carrier)
    {ε : ℝ} (hε : 0 ≤ ε) (hP : RegularData (S.truncate 0) V ε) :
    ∃ U : Cfg[S.truncate 0],
      MinimalField (S.truncate 0) hG (6 * Real.sqrt N * ε) V U ∧
      CriticalField (S.truncate 0) hG U ∧
      ∀ W ∈ DataFibre (S.truncate 0) G V, W = U := by
  let T := S.truncate 0
  let U := retainedInitialConfig S V
  have hU : LatticeKappa.IsGField G U := fun i x => hV (initialBond S i x)
  have hData : layerData T U = V := retained_initial_layerData S V
  have hUnique (W : Cfg[T]) (hW : W ∈ DataFibre T G V) : W = U := by
    funext i x
    let c := initialBond S i x
    have h := congrFun hW.2 c
    rw [layerData_scale_zero (S := T) W c rfl] at h
    change W i (crd S 0 (S.ef x)) = U i x at h
    rwa [crd_zero_emb S x] at h
  have hLevel : dataAtLevel T V 0 = U := retained_initial_dataAtLevel S V
  have hPlaquettes (μ ν : Fin 4) (x : Site (SequenceAverages.N0 S)) (hμν : μ ≠ ν) :
      hs ((plaq U μ ν x : Mat) - 1) ≤ ε := by
    have hDataPlaq : IsDataPlaquette T 0 μ ν x := retained_initial_dataPlaquette S μ ν x hμν
    have h := hP 0 μ ν x hDataPlaq
    rw [hLevel] at h
    exact h
  let ε₀ := 6 * Real.sqrt N * ε
  have hN : (1 : ℝ) ≤ N := by exact_mod_cast NeZero.pos N
  have hsN : 1 ≤ Real.sqrt (N : ℝ) := by simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt hN
  have hε₀ : ε ≤ ε₀ := by
    apply le_mul_of_one_le_left hε
    linarith only [hsN]
  have hSpacing : sp T.L T.k 0 = a0 T := by simp only [sp, a0, pow_zero, one_mul]
  have hReg : RegularField T hG U ε₀ := by
    refine ⟨hU, fun j _ => ⟨?_, ?_⟩⟩
    · intro μ ν x hμν hx
      by_cases hj : j = 0
      · subst j
        have ha : a0 T ≠ 0 := (a0_pos T).ne'
        rw [hSpacing, div_self ha, one_pow, mul_one]
        exact (hPlaquettes μ ν x hμν).trans hε₀
      · have h := hx.1
        change S.ef x ∈ (S.truncate 0).Ω j at h
        rw [S.truncate_Ω_of_lt (Nat.pos_of_ne_zero hj)] at h
        exact (Set.notMem_empty _ h).elim
    · intro μ x hx _
      by_cases hj : j = 0
      · subst j
        have hJ := current_plaquettes (aC T) hG hU.gauge μ x
          (fun ν hν y _ => hPlaquettes ν μ y hν)
        have ha : ‖aC T‖ = a0 T := by
          rw [aC, Complex.norm_real, Real.norm_of_nonneg (a0_pos T).le]
        rw [ha, inv_pow, ← div_eq_mul_inv] at hJ
        rw [hSpacing]
        exact hJ
      · change S.ef x ∈ (S.truncate 0).Ω j at hx
        rw [S.truncate_Ω_of_lt (Nat.pos_of_ne_zero hj)] at hx
        exact (Set.notMem_empty _ hx).elim
  refine ⟨U, ⟨⟨hU, hData⟩, hReg, ?_⟩, retained_initial_critical hG S U, hUnique⟩
  · intro W hW _
    rw [hUnique W hW]

end

end CoreLean.RetainedVariational
