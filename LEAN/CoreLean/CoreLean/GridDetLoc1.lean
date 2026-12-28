module

public import CoreLean.DetDefs
public import CoreLean.WilsonLoop.GaugeGroup.LieSpace
public import CoreLean.WilsonLoop.Core.VariationalCovariance
public import CoreLean.GridCellsPi
public import CoreLean.GridX0

@[expose] public section

/-! # The determinant terms under grid maps: the sets (`cor:determinant-locality`)

* On fine sites `Y⁻ = Y` (`Yminus_eq`): distinct sites are at least `a₀` apart.
* The fine sites within `a_n` of `X(ω)` lie in `X⁺(ω)` (`xplusF_sub_Xplus`).
* At the parameters `1_σ` the coefficient of a walk is `1` if the cells of `σ₀(b)` which meet `X⁺(ω)` lie in `σ`, and
  `0` otherwise (`cellParam_restr_one`).
* The grid map carries the fine sites of the cells of `X` onto those of the image cells (`WGrid.image_cells`).
* Every bond of the layers whose first end lies in `τ(X)` is the image of a bond (`WGrid.lbMap_surj`), and the
  transport of `Z1_b` is `Z1_{τb}` (`WGrid.transportD_single`). -/

open scoped Classical Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace GridMaps

open Lattices WalkFamilies WalkBridge SequenceAverages WalkLocal LatticePaths SequenceIndex
  BlockFormDirichlet.LayerBump

section Gen

variable {S : SeqDom} {hM : 12 ≤ S.L ^ S.mM} {hR : 12 * S.L ≤ S.R} {ΩD : Set (Tor (ellT S.L S.mT))}
  {hD : GridDirichlet S hM hR ΩD} {RW : ℕ}

/-- Two fine sites at the distance `0` are equal. -/
lemma eq_of_dinf_eq_zero {x z : Site (SequenceAverages.N0 S)} (h : Blocks.dinf x z = 0) : x = z := by
  funext ν
  have h1 : Blocks.cd (x ν - z ν) ≤ Blocks.dinf x z := Blocks.cd_le_dinf x z ν
  have h2 : Blocks.cd (x ν - z ν) = 0 := by omega
  exact sub_eq_zero.1 (Blocks.cd_eq_zero h2)

/-- **On fine sites `Y⁻ = Y`.** -/
lemma Yminus_eq (Y : Set (Site (SequenceAverages.N0 S))) : Yminus (S := S) Y = Y := by
  ext x
  refine ⟨fun h => h.1, fun hx => ⟨hx, fun z hz => ?_⟩⟩
  have hne : x ≠ z := fun h => hz (h ▸ hx)
  have h1 : 1 ≤ Blocks.dinf x z := by
    by_contra h0
    exact hne (eq_of_dinf_eq_zero (by omega))
  rw [dist_ef_eq]
  have ha : 0 < SequenceAverages.a0 S := eta_pos (k := S.k) S.Lpos
  exact le_mul_of_one_le_left ha.le (by exact_mod_cast h1)

/-- `a_n = L^n a₀`. -/
lemma sp_eq_a0 (n : ℕ) : sp S.L S.k n = ((S.L ^ n : ℕ) : ℝ) * SequenceAverages.a0 S := by
  show sp S.L S.k n = ((S.L ^ n : ℕ) : ℝ) * eta S.L S.k
  simp only [sp]
  push_cast
  ring

/-- **The fine sites within `a_n` of `X(ω)` lie in `X⁺(ω)`.** -/
lemma xplusF_sub_Xplus (n : ℕ) (ω : RWalk hD RW) : xplusF (S.L ^ n) ω.X ⊆ S.ef ⁻¹' Xplus n ω := by
  rintro y ⟨x, hx, w, hw, rfl⟩
  obtain ⟨c, hc, hxc⟩ := Set.mem_iUnion₂.mp hx
  refine Set.mem_iUnion₂.mpr ⟨c, hc, Metric.mem_closedBall.2 ?_⟩
  have h1 : dist (S.ef x) (cubeC hM hR (q := c.1)) ≤ (((c.2 + 9 : ℕ) : ℝ) + 1) * sM S c.1.1 := hxc
  have h2 : dist (S.ef (ofs x w)) (S.ef x) ≤ sp S.L S.k n := by
    rw [dist_ef_eq, sp_eq_a0]
    have hd := dinf_ofs_le x hw
    have ha : 0 < SequenceAverages.a0 S := eta_pos (k := S.k) S.Lpos
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hd) ha.le
  have h3 := dist_triangle (S.ef (ofs x w)) (S.ef x) (cubeC hM hR (q := c.1))
  push_cast at h1
  linarith

end Gen

section Param

variable {S : SeqDom} {hM : 12 ≤ S.L ^ S.mM} {hR : 12 * S.L ≤ S.R}
  {ΩD : Set (Tor (ellT S.L S.mT))} {hD : GridDirichlet S hM hR ΩD} [Fact (S.IsWide ΩD)] {RW : ℕ} {m n : ℕ}
  (hmn : m + n ≤ S.mT + S.k)

/-- **The coefficient of a walk at the parameters `1_σ`**: `1` if the cells of `σ₀(b)` which meet `X⁺(ω)` lie in
`σ`, `0` otherwise. -/
lemma cellParam_restr_one (b : LBond S) (σ : Finset (Pb hmn b)) (ω₀ : RWalk hD RW) :
    cellParam (cellsP hmn (cell (piSide (S := S) m n) (kb m n b))) (extP hmn b (restrP σ fun _ => 1)) ω₀ =
      if (↑(cellsP hmn (cell (piSide (S := S) m n) (kb m n b)) ω₀) : Set (Tor (ellT S.L S.mT))) ⊆
        ↑(σ.map ⟨Subtype.val, Subtype.val_injective⟩) then 1 else 0 := by
  unfold cellParam
  split_ifs with h
  · refine Finset.prod_eq_one fun c hc => ?_
    obtain ⟨p, hp, rfl⟩ := Finset.mem_map.1 (h hc)
    simp [extP, restrP, p.2, hp]
  · rw [Set.not_subset] at h
    obtain ⟨c, hc, hcσ⟩ := h
    refine Finset.prod_eq_zero hc ?_
    unfold extP
    split_ifs with h0
    · have hn : (⟨c, h0⟩ : Pb hmn b) ∉ σ := fun hm => hcσ (Finset.mem_map.2 ⟨_, hm, rfl⟩)
      simp [restrP, hn]
    · rfl

end Param

namespace WGrid

variable (G : WGrid)

/-- **The grid map carries the fine sites of the cells of `X` onto those of the image cells**, when `X` is the set of
the fine sites of its cells. -/
theorem image_cells {m n' : ℕ} (X : Finset (Tor (ellT G.T.L G.T.mT)))
    (hXL : ∀ c ∈ X, c ∈ Lat (ellT G.T.L G.T.mT) (piSide (S := G.T) m n'))
    (hXX : G.X = G.T.ef ⁻¹' ⋃ c ∈ X, cell (piSide (S := G.T) m n') c)
    (hN : G.S.L ^ (m + n') < SequenceAverages.N0 G.T) (hN' : G.S.L ^ (m + n') < SequenceAverages.N0 G.T') :
    G.τ.map '' G.X = G.T'.ef ⁻¹' ⋃ c ∈ X, cell (piSide (S := G.T') m n') (G.cellMap c) := by
  have hps : piSide (S := G.T') m n' = piSide (S := G.T) m n' := by
    rw [WalkFamilies.piSide_eq, WalkFamilies.piSide_eq]
    show ((G.S'.L ^ (m + n') : ℕ) : ℝ) * eta G.S'.L G.S'.k = ((G.S.L ^ (m + n') : ℕ) : ℝ) * eta G.S.L G.S.k
    rw [G.hL, G.hk]
  have ha : SequenceAverages.a0 G.T' = SequenceAverages.a0 G.T := by
    show eta G.S'.L G.S'.k = eta G.S.L G.S.k
    rw [G.hL, G.hk]
  have ha0 : 0 < SequenceAverages.a0 G.T := eta_pos (k := G.T.k) G.T.Lpos
  have hcX : ∀ c ∈ X, crd G.T 0 c ∈ G.X := fun c hc => by
    rw [hXX]
    refine Set.mem_iUnion₂.2 ⟨c, hc, ?_⟩
    show G.T.ef (crd G.T 0 c) ∈ cell _ c
    rw [latPt_spec G.T (hXL c hc), mem_cell, sub_self, norm_zero]
    exact (div_pos (piSide_pos m n') two_pos).le
  rw [hps]
  ext y'
  constructor
  · rintro ⟨x, hx, rfl⟩
    have hx' := hx
    rw [hXX] at hx'
    obtain ⟨c, hc, hxc⟩ := Set.mem_iUnion₂.1 hx'
    exact Set.mem_iUnion₂.2 ⟨c, hc, (G.mem_cell_map (hXL c hc) (hcX c hc) hx _).2 hxc⟩
  · intro hy
    obtain ⟨c, hc, hyc⟩ := Set.mem_iUnion₂.1 hy
    set z := G.τ.map (crd G.T 0 c) with hz
    set u : Fin 4 → ℤ := (fun i => (y' i - z i).valMinAbs) ∘ G.τ.σ with hu_def
    -- the distance of `y'` from the image centre is at most half the side
    have hd : 2 * Blocks.dinf y' z ≤ G.S.L ^ (m + n') := by
      have h1 : dist (G.T'.ef y') (G.cellMap c) ≤ piSide (S := G.T) m n' / 2 := by
        rw [dist_eq_norm]; exact mem_cell.1 hyc
      unfold cellMap at h1
      rw [← hz, dist_ef_eq, ha, WalkFamilies.piSide_eq] at h1
      have e : eta G.T.L G.T.k = SequenceAverages.a0 G.T := rfl
      rw [e] at h1
      have h2 : (2 * (Blocks.dinf y' z : ℝ)) * SequenceAverages.a0 G.T ≤
          ((G.T.L ^ (m + n') : ℕ) : ℝ) * SequenceAverages.a0 G.T := by linarith
      have h3 := le_of_mul_le_mul_right h2 ha0
      have h4 : 2 * Blocks.dinf y' z ≤ G.T.L ^ (m + n') := by exact_mod_cast h3
      exact h4
    have hu : ∀ i, 2 * |u i| < (SequenceAverages.N0 G.T : ℤ) := fun i => by
      have h1 : Blocks.cd (y' (G.τ.σ i) - z (G.τ.σ i)) ≤ Blocks.dinf y' z := Blocks.cd_le_dinf y' z (G.τ.σ i)
      have h2 : ((Blocks.cd (y' (G.τ.σ i) - z (G.τ.σ i)) : ℕ) : ℤ) = |u i| := Int.natCast_natAbs _
      have h3 : (2 * Blocks.cd (y' (G.τ.σ i) - z (G.τ.σ i)) : ℤ) < SequenceAverages.N0 G.T := by exact_mod_cast (by omega)
      rw [← h2]
      exact h3
    have hu' : ∀ i, 2 * |u i| < (SequenceAverages.N0 G.T' : ℤ) := fun i => by
      have h1 : Blocks.cd (y' (G.τ.σ i) - z (G.τ.σ i)) ≤ Blocks.dinf y' z := Blocks.cd_le_dinf y' z (G.τ.σ i)
      have h2 : ((Blocks.cd (y' (G.τ.σ i) - z (G.τ.σ i)) : ℕ) : ℤ) = |u i| := Int.natCast_natAbs _
      have h3 : (2 * Blocks.cd (y' (G.τ.σ i) - z (G.τ.σ i)) : ℤ) < SequenceAverages.N0 G.T' := by exact_mod_cast (by omega)
      rw [← h2]
      exact h3
    -- the preimage `crd c + u` lies in the cell of `c`
    have hdx : Blocks.dinf (ofs (crd G.T 0 c) u) (crd G.T 0 c) = Blocks.dinf y' z := by
      unfold Blocks.dinf
      conv_rhs => rw [← Finset.map_univ_equiv G.τ.σ, Finset.sup_map]
      refine Finset.sup_congr rfl fun ν _ => ?_
      unfold Blocks.cd
      rw [vma_ofs_sub _ u hu ν]
      rfl
    have hxX : ofs (crd G.T 0 c) u ∈ G.X := by
      rw [hXX]
      refine Set.mem_iUnion₂.2 ⟨c, hc, ?_⟩
      show G.T.ef (ofs (crd G.T 0 c) u) ∈ cell _ c
      rw [mem_cell, ← dist_eq_norm]
      have h1 : dist (G.T'.ef y') (G.cellMap c) ≤ piSide (S := G.T) m n' / 2 := by
        rw [dist_eq_norm]; exact mem_cell.1 hyc
      unfold cellMap at h1
      rw [← hz, dist_ef_eq, ha] at h1
      calc dist (G.T.ef (ofs (crd G.T 0 c) u)) c
          = dist (G.T.ef (ofs (crd G.T 0 c) u)) (G.T.ef (crd G.T 0 c)) := by rw [latPt_spec G.T (hXL c hc)]
        _ = _ := by rw [dist_ef_eq, hdx]
        _ ≤ _ := h1
    refine ⟨ofs (crd G.T 0 c) u, hxX, ?_⟩
    rw [G.τ.map_ofs (hcX c hc) hxX hu hu', ← hz, hu_def, Function.comp_assoc, Equiv.self_comp_symm,
      Function.comp_id]
    exact (ofs_vma z y').symm

/-- **Every bond of the layers of the second setting whose first end is the image of a site of `X` is the image of a
bond** (`mkBond`). -/
theorem lbMap_surj (b' : LBond G.T') {x : Site (SequenceAverages.N0 G.T)} (hx : x ∈ G.X)
    (hb' : initialFine G.T' b' = G.τ.map x) : ∃ c, ∃ hc : initialFine G.T c ∈ G.X, G.lbMap c hc = b' :=
  ⟨G.mkBond b' hx hb', by have := G.initialFine_mkBond b' hx hb'; rw [this]; exact hx, G.lbMap_mkBond b' hx hb'⟩

/-- **The transport of `Z1_b` is `Z1_{τb}`.** -/
lemma transportD_single {N : ℕ} (b : LBond G.T) (hb : initialFine G.T b ∈ G.X) (Z : Matrix (Fin N) (Fin N) ℂ) :
    G.transportD (Pi.single (M := fun _ => Matrix (Fin N) (Fin N) ℂ) b Z) =
      Pi.single (M := fun _ => Matrix (Fin N) (Fin N) ℂ) (G.lbMap b hb) Z := by
  funext c'
  by_cases h : ∃ c, ∃ hc : initialFine G.T c ∈ G.X, G.lbMap c hc = c'
  · obtain ⟨c, hc, rfl⟩ := h
    rw [G.transportD_map _ c hc]
    by_cases hcb : c = b
    · subst hcb
      simp
    · rw [Pi.single_eq_of_ne hcb, Pi.single_eq_of_ne fun e => hcb (G.lbMap_inj hc hb e)]
  · rw [G.transportD_nmem _ h, Pi.single_eq_of_ne fun e => h ⟨b, hb, e.symm⟩]

end WGrid

end GridMaps
end CoreLean
