module

public import CoreLean.OldTerms
public import CoreLean.GridWalks
public import CoreLean.GridCellBase

@[expose] public section

/-! # `lem:walk-locality-layers`, the cubes: membership in `𝒟` for cubes of every level

A cube of the side `2M_wa_j` belongs to `𝒟_j` iff one of its `2⁴` sub-cubes of the grid of the side `M_wa_j` lies in
`Ω_j` and not in `Ω_{j+1}` (`Domains.InD`). The centre of the sub-cube `ε` is the fine site `ref(□) + w_ε`,
`w_ε ∈ {0, L^{m_M+j}}⁴` (`gcSite`, `qT_gc`), and the sub-cube lies in `Ω_i` iff the fine sites within `L^{m_M+j}/2` of
its centre do (`gcube_sub_iff`, from `cell_sub_iff`, the domains being unions of cubes of odd grids); these sites lie in
`□̃⁰` (`ball_gcSite_sub_enl`). A grid map carries the centres (`GridMap.gcSite_cubeMap`) and the fine balls about them
(`GridMap.ball_iff`); so, where the layers and the Dirichlet domains of the two settings correspond at the sites of its
set (`GridMap.LayersCorr`), a cube of any level whose `□̃⁰` lies in the set belongs to `𝒟` iff its image belongs to `𝒟'`
(`GridMap.inD_cubeMap_iff`). This is the first step of the proof of `lem:walk-locality-layers`.
* `coe_val_natCast_mul`, `gcOfs`, `gcSite`, `qT_gc`, `sM_eq_odd`, `gcube_sub_iff`, `ball_gcSite_sub_enl`,
  `gcSite_mem_enl`, `GridMap.LayersCorr`, `GridMap.gcSite_cubeMap`, `GridMap.inD_cubeMap_iff`. -/

open scoped Matrix.Norms.L2Operator
noncomputable section
namespace CoreLean
namespace GridMaps
open Lattices WalkLocal WalkFamilies SequenceAverages LatticePaths WalkBridge PartitionUnity

variable {T : SeqDom} {hM : 12 ≤ T.L ^ T.mM} {hR : 12 * T.L ≤ T.R}

/-- A natural number as a fine coordinate: its residue modulo `N₀` gives the same point of the circle. -/
lemma coe_val_natCast_mul (m : ℕ) :
    ((((m : ZMod (SequenceAverages.N0 T)).val : ℝ) * eta T.L T.k : ℝ) : AddCircle (ellT T.L T.mT)) =
      (((m : ℝ) * eta T.L T.k : ℝ) : AddCircle (ellT T.L T.mT)) := by
  have hp : ellT T.L T.mT = (SequenceAverages.N0 T : ℝ) * eta T.L T.k :=
    ellT_eq_N T.Lpos (SequenceAverages.N0_eq T)
  have hdm := Nat.mod_add_div m (SequenceAverages.N0 T)
  rw [ZMod.val_natCast]
  have hdm' : ((m % SequenceAverages.N0 T : ℕ) : ℝ) +
      (SequenceAverages.N0 T : ℝ) * ((m / SequenceAverages.N0 T : ℕ) : ℝ) = (m : ℝ) := by exact_mod_cast hdm
  have e : ((m % SequenceAverages.N0 T : ℕ) : ℝ) * eta T.L T.k =
      (m : ℝ) * eta T.L T.k + (((-((m / SequenceAverages.N0 T : ℕ) : ℤ)) : ℤ) : ℝ) * ellT T.L T.mT := by
    rw [hp]
    simp only [Int.cast_neg, Int.cast_natCast]
    linear_combination (eta T.L T.k) * hdm'
  rw [e, AddCircle.coe_add, coe_int_mul_period, add_zero]

/-- **The offset of the centre of the sub-cube `ε`** from the reference site of a walk cube. -/
def gcOfs (q : (WalkBridge.toScales T hM hR).Idx) (ε : Fin 4 → Bool) : Fin 4 → ℤ :=
  fun μ => if ε μ then ((T.L ^ (T.mM + (q.1 : ℕ)) : ℕ) : ℤ) else 0

/-- **The fine site of the centre of the sub-cube `ε`** of a walk cube. -/
def gcSite (q : (WalkBridge.toScales T hM hR).Idx) (ε : Fin 4 → Bool) : Site (SequenceAverages.N0 T) :=
  ofs (refSite (N := SequenceAverages.N0 T) T.L T.mM q.1 q.2) (gcOfs q ε)

/-- **The centre of the sub-cube `ε` is the point of its fine site.** -/
lemma qT_gc (q : (WalkBridge.toScales T hM hR).Idx) (ε : Fin 4 → Bool) :
    qT (ellT T.L T.mT) (gc (WalkBridge.toScales T hM hR) q.1 q.2 ε) = T.ef (gcSite q ε) := by
  funext μ
  show _ = ((((gcSite q ε μ).val : ℝ) * eta T.L T.k : ℝ) : AddCircle (ellT T.L T.mT))
  set P : ℕ := T.L ^ (T.mM + (q.1 : ℕ)) with hP
  have hs : (WalkBridge.toScales T hM hR).s q.1 = (P : ℝ) * eta T.L T.k := by
    show ((T.L ^ T.mM : ℕ) : ℝ) * sp T.L T.k q.1 = _
    simp only [sp, hP, pow_add]; push_cast; ring
  have hsite : gcSite q ε μ = (((q.2 μ).val * P + (if ε μ then P else 0) : ℕ) : ZMod (SequenceAverages.N0 T)) := by
    simp only [gcSite, gcOfs, ofs, refSite, Pi.add_apply, hP]
    split_ifs <;> push_cast <;> ring
  rw [hsite, coe_val_natCast_mul]
  show (((gc (WalkBridge.toScales T hM hR) q.1 q.2 ε μ : ℝ)) : AddCircle (ellT T.L T.mT)) = _
  congr 1
  simp only [gc, cen, corner, hs]
  split_ifs <;> push_cast <;> ring

/-- The side of the grid of the walk cubes of the level `j` is the odd multiple `L^{m_M+j}` of `a₀`. -/
lemma sM_eq_odd (j : ℕ) : sM T j = (((2 * Blocks.half T.L (T.mM + j) + 1 : ℕ) : ℝ) * SequenceAverages.a0 T) := by
  rw [Blocks.two_half_add_one T.L_odd]
  simp only [sM, sp, SequenceAverages.a0, pow_add]; push_cast; ring

/-- **A sub-cube of a walk cube lies in a union `A` of cells of the side `Ma_i` iff the fine sites within `L^{m_M+j}/2`
of its centre do.** -/
lemma gcube_sub_iff_cells (q : (WalkBridge.toScales T hM hR).Idx) (ε : Fin 4 → Bool) (i : ℕ)
    {A C : Set (Tor (ellT T.L T.mT))} (hC : C ⊆ Lat (ellT T.L T.mT) (sM T i)) (hA : A = ⋃ x ∈ C, cell (sM T i) x) :
    gcube (WalkBridge.toScales T hM hR) q.1 (gc (WalkBridge.toScales T hM hR) q.1 q.2 ε) ⊆ qT (ellT T.L T.mT) ⁻¹' A ↔
      ∀ y, Blocks.dinf y (gcSite q ε) ≤ Blocks.half T.L (T.mM + (q.1 : ℕ)) → T.ef y ∈ A := by
  obtain ⟨hGl, -, hiff⟩ := walk_gridCell hM hR q ε
  set G := qT (ellT T.L T.mT) (gc (WalkBridge.toScales T hM hR) q.1 q.2 ε) with hG
  have hGe : G = T.ef (gcSite q ε) := qT_gc q ε
  -- the sub-cube as a cell of the torus
  have hcell : gcube (WalkBridge.toScales T hM hR) q.1 (gc (WalkBridge.toScales T hM hR) q.1 q.2 ε) ⊆
      qT (ellT T.L T.mT) ⁻¹' A ↔ cell (sM T q.1) G ⊆ A := by
    constructor
    · intro h p hp
      choose y hy using fun ν => QuotientAddGroup.mk_surjective (p ν)
      have hp' : qT (ellT T.L T.mT) y = p := funext fun ν => hy ν
      rw [← hp'] at hp ⊢
      exact h ((hiff y).1 hp)
    · intro h y hy
      exact h ((hiff y).2 hy)
  rw [hcell]
  have hGl' : G ∈ Lat (ellT T.L T.mT) (((2 * Blocks.half T.L (T.mM + (q.1 : ℕ)) + 1 : ℕ) : ℝ) *
      SequenceAverages.a0 T) := by rw [← sM_eq_odd]; exact hGl
  have hC' : C ⊆ Lat (ellT T.L T.mT) (((2 * Blocks.half T.L (T.mM + i) + 1 : ℕ) : ℝ) * SequenceAverages.a0 T) := by
    rw [← sM_eq_odd]; exact hC
  have hA' : A = RetainedSmallField.cubesOf T (((2 * Blocks.half T.L (T.mM + i) + 1 : ℕ) : ℝ) *
      SequenceAverages.a0 T) C := by
    rw [hA, ← sM_eq_odd]; rfl
  rw [hA', sM_eq_odd, cell_sub_iff hC' hGl', hGe, crd_ef0]

/-- **A sub-cube of a walk cube lies in `Ω_i` iff the fine sites within `L^{m_M+j}/2` of its centre do.** -/
lemma gcube_sub_iff (q : (WalkBridge.toScales T hM hR).Idx) (ε : Fin 4 → Bool) (i : ℕ) :
    gcube (WalkBridge.toScales T hM hR) q.1 (gc (WalkBridge.toScales T hM hR) q.1 q.2 ε) ⊆
        (WalkBridge.toDomains T hM hR).Ω i ↔
      ∀ y, Blocks.dinf y (gcSite q ε) ≤ Blocks.half T.L (T.mM + (q.1 : ℕ)) → T.ef y ∈ T.Ω i := by
  rcases Nat.eq_zero_or_pos i with h0 | hi1
  · subst h0
    change _ ⊆ qT (ellT T.L T.mT) ⁻¹' T.Ω 0 ↔ _
    rw [T.Ω_zero]
    exact ⟨fun _ _ _ => Set.mem_univ _, fun _ => Set.subset_univ _⟩
  by_cases hik : i ≤ T.k
  · obtain ⟨C, hC, hΩ⟩ := T.cubes i hi1 hik
    exact gcube_sub_iff_cells q ε i hC hΩ
  · push Not at hik
    change _ ⊆ qT (ellT T.L T.mT) ⁻¹' T.Ω i ↔ _
    rw [T.Ω_top i hik]
    constructor
    · intro h
      exact absurd (h (((walk_gridCell hM hR q ε).2.2 _).1
        (Metric.mem_closedBall_self (div_nonneg (WalkLocal.sM_pos _).le zero_le_two)))) (Set.notMem_empty _)
    · intro h
      exact absurd (h (gcSite q ε) (by
        have h0 : Blocks.dinf (gcSite q ε) (gcSite q ε) = 0 :=
          Nat.le_zero.1 (Finset.sup_le fun ν _ => by rw [sub_self, Blocks.cd_zero])
        rw [h0]; exact Nat.zero_le _)) (Set.notMem_empty _)

/-- **A sub-cube of a walk cube lies in `Ω_D` iff the fine sites within `L^{m_M+j}/2` of its centre do.** -/
lemma gcube_sub_iff_dirichlet {ΩD : Set (Tor (ellT T.L T.mT))} (hD : GridDirichlet T hM hR ΩD)
    (q : (WalkBridge.toScales T hM hR).Idx) (ε : Fin 4 → Bool) :
    gcube (WalkBridge.toScales T hM hR) q.1 (gc (WalkBridge.toScales T hM hR) q.1 q.2 ε) ⊆
        (toDomainsDirichlet T hM hR hD).ΩD ↔
      ∀ y, Blocks.dinf y (gcSite q ε) ≤ Blocks.half T.L (T.mM + (q.1 : ℕ)) → T.ef y ∈ ΩD := by
  rcases id hD with h | h
  · change _ ⊆ qT (ellT T.L T.mT) ⁻¹' ΩD ↔ _
    simp only [h, Set.preimage_univ, Set.subset_univ, Set.mem_univ, implies_true]
  · refine gcube_sub_iff_cells q ε 0
      (C := {x | x ∈ Lat (ellT T.L T.mT) (sM T 0) ∧ cell (sM T 0) x ⊆ ΩD}) (fun x hx => hx.1)
      (Set.Subset.antisymm (fun y hy => ?_) (Set.iUnion₂_subset fun x hx => hx.2))
    obtain ⟨g, hyc, hsub⟩ := h y hy
    exact Set.mem_iUnion₂.2 ⟨_, ⟨fun ν => ⟨g ν, rfl⟩, hsub⟩, hyc⟩

/-- **The fine ball of the radius `L^{m_M+j}/2` about the centre of a sub-cube lies in `□̃⁰`.** -/
lemma ball_gcSite_sub_enl (q : (WalkBridge.toScales T hM hR).Idx) (ε : Fin 4 → Bool)
    (h2P : 2 * T.L ^ (T.mM + (q.1 : ℕ)) < SequenceAverages.N0 T) {y : Site (SequenceAverages.N0 T)}
    (hy : Blocks.dinf y (gcSite q ε) ≤ Blocks.half T.L (T.mM + (q.1 : ℕ))) : y ∈ enl q 0 := by
  rw [mem_enl_iff_vma]
  intro ν
  set P : ℕ := T.L ^ (T.mM + (q.1 : ℕ)) with hP
  set h : ℕ := Blocks.half T.L (T.mM + (q.1 : ℕ)) with hh
  have hodd : 2 * h + 1 = P := Blocks.two_half_add_one T.L_odd _
  have hoddZ : 2 * (h : ℤ) + 1 = ((T.L ^ (T.mM + (q.1 : ℕ)) : ℕ) : ℤ) := by rw [← hP]; exact_mod_cast hodd
  -- the offset of `y` from the centre of the sub-cube
  set d : ℤ := (y ν - gcSite q ε ν).valMinAbs with hd
  have hdle : |d| ≤ (h : ℤ) := by
    have h1 : Blocks.cd (y ν - gcSite q ε ν) ≤ Blocks.dinf y (gcSite q ε) := Blocks.cd_le_dinf _ _ ν
    have h2 : ((Blocks.cd (y ν - gcSite q ε ν) : ℕ) : ℤ) = |d| := Int.natCast_natAbs _
    rw [← h2]; exact_mod_cast h1.trans hy
  -- the offset of the centre of the sub-cube from the site below the centre of the cube
  set o : ℤ := gcOfs q ε ν - h with ho
  have hgc : gcSite q ε ν - ciSite q ν = ((o : ℤ) : ZMod (SequenceAverages.N0 T)) := by
    rw [ciSite_eq]
    simp only [gcSite, ofs, ho, Pi.add_apply, hh]
    push_cast
    ring
  have hyc : y ν - ciSite q ν = (((d + o : ℤ)) : ZMod (SequenceAverages.N0 T)) := by
    have e1 : y ν - gcSite q ε ν = ((d : ℤ) : ZMod (SequenceAverages.N0 T)) := (ZMod.coe_valMinAbs _).symm
    have : y ν - ciSite q ν = (y ν - gcSite q ε ν) + (gcSite q ε ν - ciSite q ν) := by ring
    rw [this, e1, hgc]; push_cast; ring
  have hob : -(h : ℤ) ≤ o ∧ o ≤ (h : ℤ) + 1 := by
    simp only [ho, gcOfs]
    split_ifs <;> constructor <;> omega
  have hN : (2 * P : ℤ) < SequenceAverages.N0 T := by exact_mod_cast h2P
  rw [hyc, Blocks.valMinAbs_intCast (by rw [abs_le] at hdle; omega) (by rw [abs_le] at hdle; omega)]
  rw [abs_le] at hdle
  simp only [zero_add, Nat.cast_one, one_mul]
  constructor <;> omega

lemma gcSite_mem_enl (q : (WalkBridge.toScales T hM hR).Idx) (ε : Fin 4 → Bool)
    (h2P : 2 * T.L ^ (T.mM + (q.1 : ℕ)) < SequenceAverages.N0 T) : gcSite q ε ∈ enl q 0 :=
  ball_gcSite_sub_enl q ε h2P (by
    have h0 : Blocks.dinf (gcSite q ε) (gcSite q ε) = 0 :=
      Nat.le_zero.1 (Finset.sup_le fun ν _ => by rw [sub_self, Blocks.cd_zero])
    rw [h0]; exact Nat.zero_le _)

section Map

variable {T' : SeqDom} {hM' : 12 ≤ T'.L ^ T'.mM} {hR' : 12 * T'.L ≤ T'.R} {n : ℕ}
  {X : Set (Site (SequenceAverages.N0 T))}

/-- **The domains of the two settings correspond at the sites of the set of the grid map** (the hypothesis of
`lem:walk-locality-layers` on the domains `Ω_i`; the Dirichlet domains are the tori). -/
def GridMap.LayersCorr (τ : GridMap T T' n X) : Prop :=
  ∀ x ∈ X, ∀ i, (T'.ef (τ.map x) ∈ T'.Ω i ↔ T.ef x ∈ T.Ω i)

/-- **The grid map carries the centres of the sub-cubes** of a cube whose `□̃⁰` lies in its set, the signs permuted. -/
lemma GridMap.gcSite_cubeMap (τ : GridMap T T' n X) (hk : T'.k = T.k) (hL : T'.L = T.L) (hmM : T'.mM = T.mM)
    (q : (WalkBridge.toScales T hM hR).Idx) (hq : (q.1 : ℕ) ≤ n + 1) (hX : enl q 0 ⊆ X)
    (h2P : 2 * T.L ^ (T.mM + (q.1 : ℕ)) < SequenceAverages.N0 T)
    (h2P' : 2 * T.L ^ (T.mM + (q.1 : ℕ)) < SequenceAverages.N0 T') (ε : Fin 4 → Bool) :
    gcSite (τ.cubeMap (hM' := hM') (hR' := hR') hk q) (ε ∘ τ.σ.symm) = τ.map (gcSite q ε) := by
  have hof : gcOfs (τ.cubeMap (hM' := hM') (hR' := hR') hk q) (ε ∘ τ.σ.symm) = gcOfs q ε ∘ τ.σ.symm := by
    funext μ
    simp only [gcOfs, τ.cubeMap_level, hL, hmM, Function.comp_apply]
  have hw : ∀ (N0 : ℕ), 2 * T.L ^ (T.mM + (q.1 : ℕ)) < N0 → ∀ i, 2 * |gcOfs q ε i| < (N0 : ℤ) := by
    intro N0 hN i
    have : (2 * T.L ^ (T.mM + (q.1 : ℕ)) : ℤ) < N0 := by exact_mod_cast hN
    simp only [gcOfs]
    split_ifs
    · rw [abs_of_nonneg (by positivity)]; push_cast at this ⊢; omega
    · simp only [abs_zero, mul_zero]; omega
  have href := hX (refSite_mem_enl q 0)
  unfold gcSite
  rw [hof, show T'.L = T.L from hL, show T'.mM = T.mM from hmM, τ.refSite_cubeMap hk hL hmM q hq href]
  exact (τ.map_ofs href (hX (gcSite_mem_enl q ε h2P)) (hw _ h2P) (hw _ h2P')).symm

/-- **A cube of `𝒟` of any level whose `□̃⁰` lies in the set of the grid map corresponds to a cube of `𝒟'`**: under
the correspondence of the domains, `τ□ ∈ 𝒟'` iff `□ ∈ 𝒟` (the first step of the proof of
`lem:walk-locality-layers`: a cube belongs to `𝒟_j` iff one of its `2⁴` sub-cubes lies in `Ω_j` and not in `Ω_{j+1}`,
which are conditions on the fine sites of the sub-cubes, `gcube_sub_iff`, and the grid map carries these sites,
`GridMap.gcSite_cubeMap`, `GridMap.ball_iff`). -/
theorem GridMap.inD_cubeMap_iff (τ : GridMap T T' n X) (hk : T'.k = T.k) (hL : T'.L = T.L) (hmM : T'.mM = T.mM)
    {ΩD : Set (Tor (ellT T.L T.mT))} (hD : GridDirichlet T hM hR ΩD) [Fact (T.IsWide ΩD)] 
    {ΩD' : Set (Tor (ellT T'.L T'.mT))} (hD' : GridDirichlet T' hM' hR' ΩD') (hcorr : τ.LayersCorr)
    (hDcorr : ∀ x ∈ X, T'.ef (τ.map x) ∈ ΩD' ↔ T.ef x ∈ ΩD)
    (q : (WalkBridge.toScales T hM hR).Idx) (hq : (q.1 : ℕ) ≤ n + 1) (hX : enl q 0 ⊆ X)
    (h2P : 2 * T.L ^ (T.mM + (q.1 : ℕ)) < SequenceAverages.N0 T)
    (h2P' : 2 * T.L ^ (T.mM + (q.1 : ℕ)) < SequenceAverages.N0 T') :
    (toDomainsDirichlet T' hM' hR' hD').InD (τ.cubeMap (hM' := hM') (hR' := hR') hk q) ↔
      (toDomainsDirichlet T hM hR hD).InD q := by
  set h : ℕ := Blocks.half T.L (T.mM + (q.1 : ℕ)) with hh
  have hhP : 2 * h < 2 * T.L ^ (T.mM + (q.1 : ℕ)) := by
    have := Blocks.two_half_add_one T.L_odd (T.mM + (q.1 : ℕ)); omega
  have key : ∀ (ε : Fin 4 → Bool) {A : Set (Tor (ellT T.L T.mT))} {A' : Set (Tor (ellT T'.L T'.mT))},
      (∀ x ∈ X, T'.ef (τ.map x) ∈ A' ↔ T.ef x ∈ A) →
      ((∀ y, Blocks.dinf y (gcSite (τ.cubeMap (hM' := hM') (hR' := hR') hk q) (ε ∘ τ.σ.symm)) ≤
          Blocks.half T'.L (T'.mM + ((τ.cubeMap (hM' := hM') (hR' := hR') hk q).1 : ℕ)) → T'.ef y ∈ A') ↔
        ∀ y, Blocks.dinf y (gcSite q ε) ≤ Blocks.half T.L (T.mM + (q.1 : ℕ)) → T.ef y ∈ A) := by
    intro ε A A' hA
    have e : Blocks.half T'.L (T'.mM + ((τ.cubeMap (hM' := hM') (hR' := hR') hk q).1 : ℕ)) = h := by
      rw [τ.cubeMap_level, hL, hmM]
    rw [τ.gcSite_cubeMap hk hL hmM q hq hX h2P h2P' ε, e]
    set x₀ := gcSite q ε
    have hx₀ : x₀ ∈ X := hX (gcSite_mem_enl q ε h2P)
    have hballX : ∀ y, Blocks.dinf y x₀ ≤ h → y ∈ X := fun y hy => hX (ball_gcSite_sub_enl q ε h2P hy)
    have hbX := τ.ball_iff (subset_refl X) hx₀ (R := h) (by omega) (by omega)
    let B : Set (Site (SequenceAverages.N0 T)) := {y | y ∈ X ∧ T.ef y ∈ A}
    have hb := τ.ball_iff (A := B) (fun y hy => hy.1) hx₀ (R := h) (by omega) (by omega)
    constructor
    · intro H y hy
      have : ∀ y', Blocks.dinf y' (τ.map x₀) ≤ h → y' ∈ τ.map '' B := fun y' hy' => by
        obtain ⟨z, hz, rfl⟩ := hbX.1 hballX y' hy'
        exact ⟨z, ⟨hz, (hA z hz).1 (H _ hy')⟩, rfl⟩
      exact (hb.2 this y hy).2
    · intro H y' hy'
      obtain ⟨z, ⟨hzX, hzΩ⟩, rfl⟩ := hb.1 (fun y hy => ⟨hballX y hy, H y hy⟩) y' hy'
      exact (hA z hzX).2 hzΩ
  have kΩ := fun (ε : Fin 4 → Bool) (i : ℕ) =>
    (gcube_sub_iff (τ.cubeMap (hM' := hM') (hR' := hR') hk q) (ε ∘ τ.σ.symm) i).trans
      ((key ε fun x hx => hcorr x hx i).trans (gcube_sub_iff q ε i).symm)
  have kD := fun (ε : Fin 4 → Bool) =>
    (gcube_sub_iff_dirichlet hD' (τ.cubeMap (hM' := hM') (hR' := hR') hk q) (ε ∘ τ.σ.symm)).trans
      ((key ε hDcorr).trans (gcube_sub_iff_dirichlet hD q ε).symm)
  constructor
  · rintro ⟨ε', h1, h2, h4⟩
    obtain ⟨ε, rfl⟩ : ∃ ε, ε' = ε ∘ τ.σ.symm :=
      ⟨ε' ∘ τ.σ, by rw [Function.comp_assoc, Equiv.self_comp_symm, Function.comp_id]⟩
    exact ⟨ε, (kΩ ε _).1 h1, fun h3 => h2 ((kΩ ε _).2 h3), fun h0 => (kD ε).1 (h4 h0)⟩
  · rintro ⟨ε, h1, h2, h4⟩
    exact ⟨ε ∘ τ.σ.symm, (kΩ ε _).2 h1, fun h3 => h2 ((kΩ ε _).1 h3), fun h0 => (kD ε).2 (h4 h0)⟩

end Map

end GridMaps
end CoreLean
