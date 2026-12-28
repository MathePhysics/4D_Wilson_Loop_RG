module

public import CoreLean.NearPartBonds
public import CoreLean.GridQStar
public import CoreLean.GridHess

@[expose] public section

/-! # The bonds of the layers of the local sequences of the cubes under grid maps

For a cube `□` with `CubeOK` and its image `τ□`, the local sequences (`cubeSpec`, the radius `r = 0`) have the domains
`Ω_i(□)` carried by `τ` at the sites within `ρ_B` of the centre (`WGrid.locDom_iff`, from `mem_Ωl_map`), and their
bonds of the layers have the scales at most `n` (`WGrid.lbondL_le`): the walk sequence has no domain of the index
`n + 1`. -/

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace GridMaps

open Lattices WalkLocal WalkFamilies WalkBridge PartitionUnity RetainedUnit LatticePaths SmallFieldDecay
  CompressedInverse SmallFieldBlocks Blocks SequenceIndex BlockFormDirichlet.LayerBump

variable {N : ℕ}

/-- **The offsets in the cells at a site near the centre are small**: `|(d - r) - 1/2| a₀ ≤ p/2` for an offset `d`
from the centre with `|d| ≤ A`, the offset `r` in the cell of the side `L^{m+i}`, and `2A + L^{m+i} ≤ N₀`,
`N₀ a₀ ≤ p`. -/
lemma small_off_of_vma (T : SeqDom) (m i : ℕ) (x : Site (SequenceAverages.N0 T)) (μ : Fin 4) (d A : ℤ)
    (hd : |d| ≤ A) (N₀ : ℕ) (hbd : 2 * A + (T.L ^ (m + i) : ℕ) ≤ (N₀ : ℤ)) {p : ℝ}
    (hp : (N₀ : ℝ) * eta T.L T.k ≤ p) :
    |(((d - rres T m i x μ : ℤ) : ℝ)) - 1 / 2| * eta T.L T.k ≤ p / 2 := by
  have he := eta_pos (k := T.k) T.Lpos
  have h1 : |rres T m i x μ| ≤ Blocks.half T.L (m + i) := abs_rres_le x μ
  have hh : 2 * (Blocks.half T.L (m + i) : ℤ) + 1 = ((T.L ^ (m + i) : ℕ) : ℤ) := by
    exact_mod_cast Blocks.two_half_add_one T.L_odd (m + i)
  have h2 : 2 * |d - rres T m i x μ| + 1 ≤ (N₀ : ℤ) := by
    have := abs_sub d (rres T m i x μ)
    omega
  have h3 : 2 * |(((d - rres T m i x μ : ℤ) : ℝ)) - 1 / 2| ≤ (N₀ : ℝ) := by
    have h4 : |(((d - rres T m i x μ : ℤ) : ℝ)) - 1 / 2| ≤ |(((d - rres T m i x μ : ℤ) : ℝ))| + 1 / 2 := by
      refine (abs_sub _ _).trans ?_
      rw [abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
    have h5 : 2 * |(((d - rres T m i x μ : ℤ) : ℝ))| + 1 ≤ (N₀ : ℝ) := by
      rw [← Int.cast_abs]
      exact_mod_cast h2
    linarith
  nlinarith

namespace WGrid

variable (G : WGrid)

/-- The local sequence of a cube (`r = 0`). -/
abbrev DL (q : Cube G.T G.hM G.hR) (hj : (q.1 : ℕ) ≤ G.T.k) : LocalSpec G.T :=
  cubeSpec G.T G.e G.m' 0 G.hme G.heM q.1 hj (cubeC G.hM G.hR (q := q))

/-- The local sequence of the image cube. -/
abbrev DL' (q : Cube G.T G.hM G.hR) (hj' : (q.1 : ℕ) ≤ G.T'.k) : LocalSpec G.T' :=
  cubeSpec G.T' G.e G.m' 0 G.hme G.heM' q.1 hj' (cubeC G.hM' G.hR' (q := G.cm q))

/-- **The domains of the index above `n` of the local sequence of a cube of the level `n` are empty.** -/
lemma Ωl_empty (q : Cube G.T G.hM G.hR) (hj : (q.1 : ℕ) ≤ G.T.k) (hqn : (q.1 : ℕ) ≤ G.n) {i : ℕ}
    (hi : G.n < i) : (G.DL q hj).Ωl i = ∅ := by
  refine Set.eq_empty_of_subset_empty (((G.DL q hj).Ωl_subset_tgt (by omega)).trans ?_)
  rcases Nat.lt_or_ge ((q.1 : ℕ) + 1) i with h | h
  · rw [(G.DL q hj).tgt_gt (by show (q.1 : ℕ) + 1 < i; omega)]
  · have hi1 : i = (G.DL q hj).j + 1 := by show i = (q.1 : ℕ) + 1; omega
    rw [hi1, (G.DL q hj).tgt_succ]
    have e : G.T.Ω ((q.1 : ℕ) + 1) = ∅ := by
      show (walkSeq G.S G.n G.mw G.hmw G.hC).Ω _ = _
      rw [walkSeq_Ω, oldSeq_Ω_gt G.S (by omega)]
      rfl
    intro z hz
    have h2 : z ∈ G.T.Ω ((q.1 : ℕ) + 1) := hz.2
    rw [e] at h2
    exact h2

/-- **The bonds of the layers of the local sequence of a cube of the level `n` have the scales at most `n`.** -/
lemma lbondL_le (q : Cube G.T G.hM G.hR) (hj : (q.1 : ℕ) ≤ G.T.k) (hqn : (q.1 : ℕ) ≤ G.n)
    (c : LBond (G.DL q hj).toSeqDom) : c.1.1 ≤ G.n := by
  obtain ⟨-, -, hΩ, -, -⟩ := c.property
  by_contra hgt
  push Not at hgt
  have e : (G.DL q hj).toSeqDom.Ω c.1.1 = ∅ := G.Ωl_empty q hj hqn hgt
  rw [e] at hΩ
  rcases hΩ with h | h <;> exact absurd h (Set.notMem_empty _)

/-- **The bonds of the layers of the local sequence of a cube of the level `j` have scales at most `j + 1`**: the local
sequence has no domain above `j + 1`. -/
lemma lbondL_le_lev (q : Cube G.T G.hM G.hR) (hj : (q.1 : ℕ) ≤ G.T.k) (c : LBond (G.DL q hj).toSeqDom) :
    c.1.1 ≤ (q.1 : ℕ) + 1 := by
  obtain ⟨-, -, hΩ, -, -⟩ := c.property
  by_contra hgt
  push Not at hgt
  have e : (G.DL q hj).toSeqDom.Ω c.1.1 = ∅ :=
    Set.eq_empty_of_subset_empty (((G.DL q hj).Ωl_subset_tgt (by omega)).trans
      (by rw [(G.DL q hj).tgt_gt (by show (q.1 : ℕ) + 1 < c.1.1; omega)]))
  rw [e] at hΩ
  rcases hΩ with h | h <;> exact absurd h (Set.notMem_empty _)

/-- **The domains of the local sequences of a cube with `CubeOK` and of its image correspond at the sites within
`ρ_B` of the centre.** -/
theorem locDom_iff {U : Config N (SequenceAverages.N0 G.T)} {U' : Config N (SequenceAverages.N0 G.T')}
    {q : Cube G.T G.hM G.hR} (hq : G.CubeOK U U' q) {z : Site (SequenceAverages.N0 G.T)}
    (hz : ∀ i, |(z i - ciSite q i).valMinAbs| ≤ (G.ρB q.1 : ℤ)) (i : ℕ) :
    G.T'.ef (G.τ.map z) ∈ (G.DL' q (G.hjT' hq)).Ωl i ↔ G.T.ef z ∈ (G.DL q (G.hjT hq)).Ωl i := by
  have hzX : z ∈ G.X := by
    have := (G.box_gen hq hz (r := 0) (by omega) 0 (fun i => by simp)).1
    rwa [ofs_zero] at this
  have hqn := hq.2.2.1
  have href := hq.2.2.2.1
  have hci := hq.2.2.2.2.1
  have hcc := G.τ.ciSite_cubeMap (hM' := G.hM') (hR' := G.hR') G.hk G.hL rfl q (by omega) href hci
  have hsmall := G.hsmall q (G.hjT hq) hqn
  have hsmall' := G.hsmall' q (G.hjT hq) hqn
  have hme := G.hme
  have heM := G.heM
  have hmw : G.T.mM = G.mw := rfl
  have hNB := G.hNB _ hq.2.2.1
  have hNB' := G.hNB' _ hq.2.2.1
  have h3 := G.hρB3 _ hq.2.2.1
  have hTz : (SequenceAverages.N0 G.T : ℤ) = (SequenceAverages.N0 (walkSeq G.S G.n G.mw G.hmw G.hC) : ℤ) := rfl
  have hTz' : (SequenceAverages.N0 G.T' : ℤ) = (SequenceAverages.N0 (walkSeq G.S' G.n G.mw G.hmw' G.hC') : ℤ) := rfl
  -- the cells of the levels up to `n + 1` are within `P`
  have hcell : ∀ i, i ≤ (q.1 : ℕ) + 1 → ((G.T.L ^ (G.m' + i) : ℕ) : ℤ) ≤ ((G.S.L ^ (G.mw + (q.1 : ℕ)) : ℕ) : ℤ) :=
    fun i hi => by
      have : G.T.L ^ (G.m' + i) ≤ G.S.L ^ (G.mw + (q.1 : ℕ)) :=
        Nat.pow_le_pow_right G.S.Lpos (by rw [hmw] at heM; omega)
      exact_mod_cast this
  have he : eta G.T'.L G.T'.k = eta G.T.L G.T.k := by
    show eta G.S'.L G.S'.k = eta G.S.L G.S.k
    rw [G.hL, G.hk]
  have hp : ((SequenceAverages.N0 G.T : ℕ) : ℝ) * eta G.T.L G.T.k ≤ ellT G.T.L G.T.mT :=
    (ellT_eq_N G.T.Lpos (SequenceAverages.N0_eq G.T)).symm.le
  have hp' : ((SequenceAverages.N0 G.T' : ℕ) : ℝ) * eta G.T.L G.T.k ≤ ellT G.T'.L G.T'.mT := by
    rw [← he]
    exact (ellT_eq_N G.T'.Lpos (SequenceAverages.N0_eq G.T')).symm.le
  have hkT : G.T'.k = G.T.k := G.hk
  have hLT : G.T'.L = G.T.L := G.hL
  have heM3 : G.e + 1 ≤ G.T.mM := G.heM
  have heM3' : G.e + 1 ≤ G.T'.mM := G.heM'
  have hDj : (G.DL q (G.hjT hq)).j = (q.1 : ℕ) := rfl
  have hjk1 : (q.1 : ℕ) + 1 ≤ G.T.k := by have := G.hjk; show _ ≤ G.S.k; omega
  have hjk1' : (q.1 : ℕ) + 1 ≤ G.T'.k := by rw [hkT]; exact hjk1
  have hmT := G.T.mM_le
  have hmT' := G.T'.mM_le
  refine mem_Ωl_map G.τ.σ hkT hLT (G.DL q (G.hjT hq)) (G.DL' q (G.hjT' hq)) rfl rfl
    (cubeSpec_rhoI hkT hLT rfl G.hme G.heM G.heM' (G.hjT hq) (G.hjT' hq) _ _)
    hjk1 (by show G.m' ≤ G.T.mM; omega) (by show G.m' ≤ G.T'.mM; omega) z (G.τ.map z) (cubeCI G.hM G.hR q)
    (cubeCI G.hM' G.hR' (G.cm q)) (cubeC_eq G.hM G.hR q) (cubeC_eq G.hM' G.hR' (G.cm q)) (fun μ => ?_)
    (fun i hi μ => ?_) (fun i _ _ => G.hcorr z hzX i)
    (fun i hi => cubeSpec_small_rho G.hme G.heM (G.hjT hq) _ hsmall i hi)
    (fun i hi => cubeSpec_small_rho G.hme G.heM (G.hjT hq) _ hsmall' i hi) (fun i hi μ => ?_) (fun i hi μ => ?_) i
  · rw [← ciSite_apply, ← ciSite_apply, hcc, G.τ.valMinAbs_sub hzX hci μ]
  · have hi2 : i ≤ (q.1 : ℕ) + 1 := hi
    have hi' : G.m' + i ≤ G.T.mM + G.n + 1 := by omega
    refine G.τ.rres_map hLT hzX (pow_dvd_pow _ hi') ?_ ?_ μ
    · have h5 : G.m' + i ≤ G.T.mT + G.T.k := by omega
      rw [SequenceAverages.N0_eq]
      exact Dvd.dvd.mul_left (pow_dvd_pow _ h5) _
    · have h5 : G.m' + i ≤ G.T'.mT + G.T'.k := by omega
      rw [SequenceAverages.N0_eq, hLT]
      exact Dvd.dvd.mul_left (pow_dvd_pow _ h5) _
  · have hc := hcell i hi
    refine small_off_of_vma G.T G.m' i z μ _ (G.ρB q.1 : ℤ) (by rw [← ciSite_apply]; exact hz μ)
      (SequenceAverages.N0 G.T) (by omega) hp
  · have hc := hcell i hi
    refine small_off_of_vma G.T G.m' i z μ _ (G.ρB q.1 : ℤ) (by rw [← ciSite_apply]; exact hz μ)
      (SequenceAverages.N0 G.T') (by omega) hp'

end WGrid

/-- **The second end of a bond as an offset of the first**: `ef(x + L^j e_μ) = ef(x) + a_j e_μ`. -/
lemma ef_ofs_single (S : SeqDom) {L : ℕ} (hL : S.L = L) (x : Site (SequenceAverages.N0 S)) (j : ℕ) (μ : Fin 4) :
    S.ef (ofs x (Pi.single μ ((L ^ j : ℕ) : ℤ))) = S.ef x + step S j μ := by
  subst hL
  rw [AverageHolo.ofs_single, SFBounds.ef_add, CoreLean.RetainedSmallField.step_eq_ef, natCast_zsmul]

namespace WGrid

variable (G : WGrid)

/-- The sites within `a` of the centre of a cube. -/
def NearC (q : Cube G.T G.hM G.hR) (a : ℤ) (z : Site (SequenceAverages.N0 G.T)) : Prop :=
  ∀ i, |(z i - ciSite q i).valMinAbs| ≤ a

/-- The step `L^j e_μ`, `j ≤ n`, from a site within `ρ_B - P` of the centre of a cube with `CubeOK`: it stays within
`ρ_B`, in `X`, and `τ` carries it. -/
lemma step_near {U : Config N (SequenceAverages.N0 G.T)} {U' : Config N (SequenceAverages.N0 G.T')}
    {q : Cube G.T G.hM G.hR} (hq : G.CubeOK U U' q) {z : Site (SequenceAverages.N0 G.T)}
    (hz : G.NearC q ((G.ρB q.1 : ℤ) - ((G.S.L ^ (G.mw + (q.1 : ℕ)) : ℕ) : ℤ)) z) {j : ℕ} (hj : j ≤ (q.1 : ℕ) + 1)
    (μ : Fin 4) :
    G.NearC q (G.ρB q.1 : ℤ) z ∧ G.NearC q (G.ρB q.1 : ℤ) (ofs z (Pi.single μ ((G.S.L ^ j : ℕ) : ℤ))) ∧ z ∈ G.X ∧
      ofs z (Pi.single μ ((G.S.L ^ j : ℕ) : ℤ)) ∈ G.X ∧
      G.τ.map (ofs z (Pi.single μ ((G.S.L ^ j : ℕ) : ℤ))) = ofs (G.τ.map z) (Pi.single (G.τ.σ μ) ((G.S.L ^ j : ℕ) : ℤ)) := by
  have hNB := G.hNB _ hq.2.2.1
  have hNB' := G.hNB' _ hq.2.2.1
  have h3 := G.hρB3 _ hq.2.2.1
  have hTz : (SequenceAverages.N0 G.T : ℤ) = (SequenceAverages.N0 (walkSeq G.S G.n G.mw G.hmw G.hC) : ℤ) := rfl
  have hTz' : (SequenceAverages.N0 G.T' : ℤ) = (SequenceAverages.N0 (walkSeq G.S' G.n G.mw G.hmw' G.hC') : ℤ) := rfl
  have hLj : ((G.S.L ^ j : ℕ) : ℤ) ≤ ((G.S.L ^ (G.mw + (q.1 : ℕ)) : ℕ) : ℤ) := by
    have h := G.heM; have h' : G.e + 1 ≤ G.mw := h; have := G.hme
    exact_mod_cast Nat.pow_le_pow_right G.S.Lpos (by omega)
  have hL0 : (0 : ℤ) ≤ ((G.S.L ^ j : ℕ) : ℤ) := by positivity
  have hv : ∀ i, |(Pi.single μ ((G.S.L ^ j : ℕ) : ℤ) : Fin 4 → ℤ) i| ≤ ((G.S.L ^ (G.mw + (q.1 : ℕ)) : ℕ) : ℤ) := fun i => by
    by_cases h : i = μ
    · subst h; rw [Pi.single_eq_same, abs_of_nonneg hL0]; exact hLj
    · rw [Pi.single_eq_of_ne h, abs_zero]; positivity
  have hP0 : (0 : ℤ) ≤ ((G.S.L ^ (G.mw + (q.1 : ℕ)) : ℕ) : ℤ) := by positivity
  have hz' : G.NearC q (G.ρB q.1 : ℤ) z := fun i => (hz i).trans (by omega)
  have hbox := G.box_gen hq hz (r := ((G.S.L ^ (G.mw + (q.1 : ℕ)) : ℕ) : ℤ)) (by omega)
  have hzX : z ∈ G.X := by have := (hbox 0 (fun i => by simp)).1; rwa [ofs_zero] at this
  have hwX := (hbox _ hv).1
  have hnear := G.near_ofs q hz hv (by omega)
  refine ⟨hz', fun i => (hnear i).trans (by omega), hzX, hwX, ?_⟩
  exact (G.τ.map_ofs hzX hwX (fun i => by have := hv i; omega) (fun i => by have := hv i; omega)).trans
    (congrArg (ofs (G.τ.map z)) (single_comp_symm G.τ.σ μ _))

/-- **The image of a bond of the layers of the local sequence** near the centre: `(j, τ(c₋), σ(μ))`. -/
def lbMapL {U : Config N (SequenceAverages.N0 G.T)} {U' : Config N (SequenceAverages.N0 G.T')}
    {q : Cube G.T G.hM G.hR} (hq : G.CubeOK U U' q) (c : LBond (G.DL q (G.hjT hq)).toSeqDom)
    (hc : G.NearC q ((G.ρB q.1 : ℤ) - ((G.S.L ^ (G.mw + (q.1 : ℕ)) : ℕ) : ℤ)) (initialFine (G.DL q (G.hjT hq)).toSeqDom c)) :
    LBond (G.DL' q (G.hjT' hq)).toSeqDom :=
  ⟨(c.1.1, G.T'.ef (G.τ.map (initialFine (G.DL q (G.hjT hq)).toSeqDom c)), G.τ.σ c.1.2.2), by
    obtain ⟨hk1, -, hΩ, hn1, hn2⟩ := c.property
    have hj := G.lbondL_le_lev q (G.hjT hq) c
    have hqn := hq.2.2.1
    obtain ⟨h0, h1, hzX, -, hτ⟩ := G.step_near hq hc hj c.1.2.2
    have e0 : c.1.2.1 = G.T.ef (initialFine (G.DL q (G.hjT hq)).toSeqDom c) := (ef_initialFine (G.DL q (G.hjT hq)).toSeqDom c).symm
    have e1 : c.1.2.1 + step (G.DL q (G.hjT hq)).toSeqDom c.1.1 c.1.2.2 =
        G.T.ef (ofs (initialFine (G.DL q (G.hjT hq)).toSeqDom c) (Pi.single c.1.2.2 ((G.S.L ^ c.1.1 : ℕ) : ℤ))) := by
      rw [e0]
      exact (ef_ofs_single G.T rfl _ _ _).symm
    have e1' : G.T'.ef (G.τ.map (initialFine (G.DL q (G.hjT hq)).toSeqDom c)) + step (G.DL' q (G.hjT' hq)).toSeqDom c.1.1 (G.τ.σ c.1.2.2) =
        G.T'.ef (G.τ.map (ofs (initialFine (G.DL q (G.hjT hq)).toSeqDom c) (Pi.single c.1.2.2 ((G.S.L ^ c.1.1 : ℕ) : ℤ)))) := by
      rw [hτ]
      exact (ef_ofs_single G.T' G.hL _ _ _).symm
    have hd0 := G.locDom_iff hq h0
    have hd1 := G.locDom_iff hq h1
    have hlat : InLat G.T'.L c.1.1 (G.τ.map (initialFine (G.DL q (G.hjT hq)).toSeqDom c)) := by
      refine G.τ.inLat_map rfl (pow_dvd_pow _ (by show c.1.1 ≤ G.mw + G.n + 1; omega)) ?_ ?_ G.hL hzX
        (initialFine_inLat _ c)
      · have h5 : c.1.1 ≤ G.T.mT + G.T.k := by have := G.hjk; show c.1.1 ≤ G.S.mT + G.S.k; omega
        rw [SequenceAverages.N0_eq]
        exact Dvd.dvd.mul_left (pow_dvd_pow _ h5) _
      · have h5 : c.1.1 ≤ G.T'.mT + G.T'.k := by
          have := G.hjk; have := G.hk; show c.1.1 ≤ G.S'.mT + G.S'.k; omega
        rw [SequenceAverages.N0_eq, show G.T'.L = G.T.L from G.hL]
        exact Dvd.dvd.mul_left (pow_dvd_pow _ h5) _
    refine ⟨by have := G.hk; show c.1.1 ≤ G.S'.k; have : c.1.1 ≤ G.S.k := hk1; omega,
      G.T'.ef_mem_TL_of hlat, ?_, ?_, ?_⟩
    · rcases hΩ with h | h
      · exact Or.inl ((hd0 c.1.1).2 (e0 ▸ h))
      · refine Or.inr ?_
        rw [e1']
        exact (hd1 c.1.1).2 (e1 ▸ h)
    · exact fun h => hn1 (e0 ▸ (hd0 (c.1.1 + 1)).1 h)
    · intro h
      rw [e1'] at h
      exact hn2 (e1 ▸ (hd1 (c.1.1 + 1)).1 h)⟩

end WGrid

namespace WGrid

variable (G : WGrid)

/-- The initial site of the image bond is the image of the initial site. -/
lemma initialFine_lbMapL {U : Config N (SequenceAverages.N0 G.T)} {U' : Config N (SequenceAverages.N0 G.T')}
    {q : Cube G.T G.hM G.hR} (hq : G.CubeOK U U' q) (c : LBond (G.DL q (G.hjT hq)).toSeqDom)
    (hc : G.NearC q ((G.ρB q.1 : ℤ) - ((G.S.L ^ (G.mw + (q.1 : ℕ)) : ℕ) : ℤ)) (initialFine (G.DL q (G.hjT hq)).toSeqDom c)) :
    initialFine (G.DL' q (G.hjT' hq)).toSeqDom (G.lbMapL hq c hc) =
      G.τ.map (initialFine (G.DL q (G.hjT hq)).toSeqDom c) :=
  SequenceAverages.crd_zero_emb (G.DL' q (G.hjT' hq)).toSeqDom _

/-- **The map of the bonds of the layers of the local sequences is injective.** -/
lemma lbMapL_inj {U : Config N (SequenceAverages.N0 G.T)} {U' : Config N (SequenceAverages.N0 G.T')}
    {q : Cube G.T G.hM G.hR} (hq : G.CubeOK U U' q) {c d : LBond (G.DL q (G.hjT hq)).toSeqDom}
    (hc : G.NearC q ((G.ρB q.1 : ℤ) - ((G.S.L ^ (G.mw + (q.1 : ℕ)) : ℕ) : ℤ)) (initialFine (G.DL q (G.hjT hq)).toSeqDom c))
    (hd : G.NearC q ((G.ρB q.1 : ℤ) - ((G.S.L ^ (G.mw + (q.1 : ℕ)) : ℕ) : ℤ)) (initialFine (G.DL q (G.hjT hq)).toSeqDom d))
    (h : G.lbMapL hq c hc = G.lbMapL hq d hd) : c = d := by
  have h1 := congrArg (initialFine (G.DL' q (G.hjT' hq)).toSeqDom) h
  rw [G.initialFine_lbMapL, G.initialFine_lbMapL] at h1
  have hcX := (G.step_near hq hc (G.lbondL_le_lev q (G.hjT hq) c) 0).2.2.1
  have hdX := (G.step_near hq hd (G.lbondL_le_lev q (G.hjT hq) d) 0).2.2.1
  have h2 := G.τ.injOn hcX hdX h1
  have hy : c.1.2.1 = d.1.2.1 := by
    rw [← ef_initialFine (G.DL q (G.hjT hq)).toSeqDom c, ← ef_initialFine (G.DL q (G.hjT hq)).toSeqDom d]
    exact congrArg (G.DL q (G.hjT hq)).toSeqDom.ef h2
  have hμ : c.1.2.2 = d.1.2.2 :=
    G.τ.σ.injective (congrArg (fun c' : LBond (G.DL' q (G.hjT' hq)).toSeqDom => c'.1.2.2) h)
  have hj : c.1.1 = d.1.1 := congrArg (fun c' : LBond (G.DL' q (G.hjT' hq)).toSeqDom => c'.1.1) h
  exact Subtype.ext (Prod.ext hj (Prod.ext hy hμ))

open Classical in
/-- **The transport of data on the bonds of the layers of the local sequences.** -/
def transportDL {U : Config N (SequenceAverages.N0 G.T)} {U' : Config N (SequenceAverages.N0 G.T')}
    {q : Cube G.T G.hM G.hR} (hq : G.CubeOK U U' q)
    (ν : LBond (G.DL q (G.hjT hq)).toSeqDom → Matrix (Fin N) (Fin N) ℂ) :
    LBond (G.DL' q (G.hjT' hq)).toSeqDom → Matrix (Fin N) (Fin N) ℂ := fun c' =>
  if h : ∃ c, ∃ hc : G.NearC q ((G.ρB q.1 : ℤ) - ((G.S.L ^ (G.mw + (q.1 : ℕ)) : ℕ) : ℤ))
      (initialFine (G.DL q (G.hjT hq)).toSeqDom c), G.lbMapL hq c hc = c' then ν h.choose else 0

lemma transportDL_map {U : Config N (SequenceAverages.N0 G.T)} {U' : Config N (SequenceAverages.N0 G.T')}
    {q : Cube G.T G.hM G.hR} (hq : G.CubeOK U U' q)
    (ν : LBond (G.DL q (G.hjT hq)).toSeqDom → Matrix (Fin N) (Fin N) ℂ) (c : LBond (G.DL q (G.hjT hq)).toSeqDom)
    (hc : G.NearC q ((G.ρB q.1 : ℤ) - ((G.S.L ^ (G.mw + (q.1 : ℕ)) : ℕ) : ℤ)) (initialFine (G.DL q (G.hjT hq)).toSeqDom c)) :
    G.transportDL hq ν (G.lbMapL hq c hc) = ν c := by
  classical
  have h : ∃ c', ∃ hc' : G.NearC q ((G.ρB q.1 : ℤ) - ((G.S.L ^ (G.mw + (q.1 : ℕ)) : ℕ) : ℤ))
      (initialFine (G.DL q (G.hjT hq)).toSeqDom c'), G.lbMapL hq c' hc' = G.lbMapL hq c hc := ⟨c, hc, rfl⟩
  unfold transportDL
  rw [dite_eq_left_of_eq_true (eq_true h)]
  exact congrArg ν (G.lbMapL_inj hq _ hc h.choose_spec.choose_spec)

lemma transportDL_nmem {U : Config N (SequenceAverages.N0 G.T)} {U' : Config N (SequenceAverages.N0 G.T')}
    {q : Cube G.T G.hM G.hR} (hq : G.CubeOK U U' q)
    (ν : LBond (G.DL q (G.hjT hq)).toSeqDom → Matrix (Fin N) (Fin N) ℂ) {c' : LBond (G.DL' q (G.hjT' hq)).toSeqDom}
    (h : ¬ ∃ c, ∃ hc : G.NearC q ((G.ρB q.1 : ℤ) - ((G.S.L ^ (G.mw + (q.1 : ℕ)) : ℕ) : ℤ))
      (initialFine (G.DL q (G.hjT hq)).toSeqDom c), G.lbMapL hq c hc = c') : G.transportDL hq ν c' = 0 := by
  classical
  unfold transportDL
  rw [dite_eq_right_of_eq_false (eq_false h)]

/-- The image of the initial site of a bond of the layers of the local sequence lies on the lattice of its scale. -/
lemma lbondL_inLat' {U : Config N (SequenceAverages.N0 G.T)} {U' : Config N (SequenceAverages.N0 G.T')}
    {q : Cube G.T G.hM G.hR} (hq : G.CubeOK U U' q) (c : LBond (G.DL q (G.hjT hq)).toSeqDom)
    (hc : G.NearC q ((G.ρB q.1 : ℤ) - ((G.S.L ^ (G.mw + (q.1 : ℕ)) : ℕ) : ℤ)) (initialFine (G.DL q (G.hjT hq)).toSeqDom c)) :
    InLat G.T'.L c.1.1 (G.τ.map (initialFine (G.DL q (G.hjT hq)).toSeqDom c)) := by
  have hj := G.lbondL_le q (G.hjT hq) hq.2.2.1 c
  have hzX := (G.step_near hq hc (G.lbondL_le_lev q (G.hjT hq) c) 0).2.2.1
  refine G.τ.inLat_map rfl (pow_dvd_pow _ (by show c.1.1 ≤ G.mw + G.n + 1; omega)) ?_ ?_ G.hL hzX
    (initialFine_inLat _ c)
  · have h5 : c.1.1 ≤ G.T.mT + G.T.k := by have := G.hjk; show c.1.1 ≤ G.S.mT + G.S.k; omega
    rw [SequenceAverages.N0_eq]
    exact Dvd.dvd.mul_left (pow_dvd_pow _ h5) _
  · have h5 : c.1.1 ≤ G.T'.mT + G.T'.k := by
      have := G.hjk; have := G.hk; show c.1.1 ≤ G.S'.mT + G.S'.k; omega
    rw [SequenceAverages.N0_eq, show G.T'.L = G.T.L from G.hL]
    exact Dvd.dvd.mul_left (pow_dvd_pow _ h5) _

/-- **The sites of the averaging box of a bond of the layers of the local sequence, of the scale `j`, have scales at least
`j - 1`** in the walk sequence: the domains of the local sequence lie in those of the walk sequence (`cubeSpec_sc_le`). -/
lemma lbondL_box_scale {U : Config N (SequenceAverages.N0 G.T)} {U' : Config N (SequenceAverages.N0 G.T')}
    {q : Cube G.T G.hM G.hR} (hq : G.CubeOK U U' q) (c : LBond (G.DL q (G.hjT hq)).toSeqDom) {v : Fin 4 → ℤ}
    (hv : ∀ i, |v i| ≤ ((radL (SequenceAverages.hS G.T) c.1.1 0 : ℕ) : ℤ)) :
    c.1.1 ≤ G.T.toDomSeq.sc (ofs (initialFine (G.DL q (G.hjT hq)).toSeqDom c) v) + 1 := by
  have key : ∀ z : Site (SequenceAverages.N0 G.T), G.T.ef z ∈ (G.DL q (G.hjT hq)).toSeqDom.Ω c.1.1 → G.T.ef z ∈ G.T.Ω c.1.1 :=
    fun z h => (G.T.toDomSeq.mem_iff z c.1.1).2
      ((((G.DL q (G.hjT hq)).toSeqDom.toDomSeq.mem_iff z c.1.1).1 h).trans
        (cubeSpec_sc_le G.hD G.hme G.heM hq.1 (G.hjT hq) z))
  have e0 : c.1.2.1 = G.T.ef (initialFine (G.DL q (G.hjT hq)).toSeqDom c) := (ef_initialFine (G.DL q (G.hjT hq)).toSeqDom c).symm
  have e1 : c.1.2.1 + step (G.DL q (G.hjT hq)).toSeqDom c.1.1 c.1.2.2 =
      G.T.ef (ofs (initialFine (G.DL q (G.hjT hq)).toSeqDom c) (Pi.single c.1.2.2 ((G.S.L ^ c.1.1 : ℕ) : ℤ))) := by
    rw [e0]
    exact (ef_ofs_single G.T rfl _ _ _).symm
  refine box_scale_of_end G.S G.hn G.mw G.hmw G.hC G.hMw (by have := G.hmw4; omega)
    (G.lbondL_le q (G.hjT hq) hq.2.2.1 c) (μ := c.1.2.2) ?_ hv
  refine c.property.2.2.1.imp (fun h => key _ (e0 ▸ h)) fun h => ?_
  have h2 := key _ (e1 ▸ h)
  exact Eq.mp (congrArg (· ∈ G.T.Ω c.1.1) (ef_ofs_single G.T rfl _ _ _)) h2

/-- **`Q` of the local sequences at the image of a bond of the layers near the centre** (the initial site within
`ρ_B - P`): `Q'` of the transported form at the image bond is `Q` of the form at the bond. -/
theorem QL_near [NeZero N] {U : Config N (SequenceAverages.N0 G.T)} {U' : Config N (SequenceAverages.N0 G.T')}
    {q : Cube G.T G.hM G.hR} (hq : G.CubeOK U U' q) (B : Form1 N (SequenceAverages.N0 G.T))
    (c : LBond (G.DL q (G.hjT hq)).toSeqDom)
    (hc : G.NearC q ((G.ρB q.1 : ℤ) - ((G.S.L ^ (G.mw + (q.1 : ℕ)) : ℕ) : ℤ)) (initialFine (G.DL q (G.hjT hq)).toSeqDom c)) :
    SequenceAverages.Qseq (G.DL' q (G.hjT' hq)).toSeqDom (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ))
        U' (G.τ.transportF1 G.X B) (G.lbMapL hq c hc) =
      SequenceAverages.Qseq (G.DL q (G.hjT hq)).toSeqDom (fun _ => True)
        (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) U B c := by
  have hj := G.lbondL_le q (G.hjT hq) hq.2.2.1 c
  have hlat := initialFine_inLat (G.DL q (G.hjT hq)).toSeqDom c
  have hlat' := G.lbondL_inLat' hq c hc
  have hjl := G.lbondL_le_lev q (G.hjT hq) c
  have hrad := G.radL_le_Pq1 hjl
  have hNB := G.hNB _ hq.2.2.1
  have hNB' := G.hNB' _ hq.2.2.1
  have h3 := G.hρB3 _ hq.2.2.1
  have hTz : (SequenceAverages.N0 G.T : ℤ) = (SequenceAverages.N0 (walkSeq G.S G.n G.mw G.hmw G.hC) : ℤ) := rfl
  have hTz' : (SequenceAverages.N0 G.T' : ℤ) = (SequenceAverages.N0 (walkSeq G.S' G.n G.mw G.hmw' G.hC') : ℤ) := rfl
  have hradz : ((radL (SequenceAverages.hS G.T) c.1.1 0 : ℕ) : ℤ) ≤ ((G.S.L ^ (G.mw + (q.1 : ℕ)) : ℕ) : ℤ) := by
    exact_mod_cast hrad
  have hr0 : (0 : ℤ) ≤ ((radL (SequenceAverages.hS G.T) c.1.1 0 : ℕ) : ℤ) := by positivity
  have hbox := G.box_gen hq hc (r := ((radL (SequenceAverages.hS G.T) c.1.1 0 : ℕ) : ℤ)) (by omega)
  have hcX : initialFine (G.DL q (G.hjT hq)).toSeqDom c ∈ G.X := (G.step_near hq hc (G.lbondL_le_lev q (G.hjT hq) c) 0).2.2.1
  have hkT : c.1.1 ≤ G.T.k := c.property.1
  have hkT' : c.1.1 ≤ G.T'.k := by have := G.hk; have : c.1.1 ≤ G.S.k := hkT; show c.1.1 ≤ G.S'.k; omega
  have e1 : upN (SequenceAverages.hS G.T) G.T.mT G.T.k c.1.1
      (SequenceAverages.crd (G.DL q (G.hjT hq)).toSeqDom c.1.1
        (G.T.ef (initialFine (G.DL q (G.hjT hq)).toSeqDom c))) = initialFine (G.DL q (G.hjT hq)).toSeqDom c :=
    upN_crd (G.DL q (G.hjT hq)).toSeqDom c.1.1 hkT _ hlat
  have e2 : upN (SequenceAverages.hS G.T') G.T'.mT G.T'.k c.1.1
      (SequenceAverages.crd (G.DL' q (G.hjT' hq)).toSeqDom c.1.1
        (G.T'.ef (G.τ.map (initialFine (G.DL q (G.hjT hq)).toSeqDom c)))) =
      G.τ.map (initialFine (G.DL q (G.hjT hq)).toSeqDom c) :=
    upN_crd (G.DL' q (G.hjT' hq)).toSeqDom c.1.1 hkT' _ hlat'
  refine (Qseq_bond (G.DL' q (G.hjT' hq)).toSeqDom U' (G.τ.transportF1 G.X B) (G.lbMapL hq c hc)).trans ?_
  refine Eq.trans ?_ (Qseq_bond (G.DL q (G.hjT hq)).toSeqDom U B c).symm
  rw [G.initialFine_lbMapL hq c hc]
  have key := Qcomp_agreeP₂ (σ := G.τ.σ) (SequenceAverages.hS G.T) (SequenceAverages.hS G.T') G.hS_eq U U' B (G.τ.transportF1 G.X B) (G.n + 1) G.lev_small G.lev_small'
    c.1.1 hkT hkT' (by omega)
    (SequenceAverages.crd (G.DL q (G.hjT hq)).toSeqDom c.1.1 (G.T.ef (initialFine (G.DL q (G.hjT hq)).toSeqDom c)))
    (SequenceAverages.crd (G.DL' q (G.hjT' hq)).toSeqDom c.1.1
      (G.T'.ef (G.τ.map (initialFine (G.DL q (G.hjT hq)).toSeqDom c)))) 0 (by
      rw [e1, e2]
      exact G.τ.agreeP_of_box hcX hbox (by omega) (by omega)) (fun v hv μ => by
      rw [e1, e2]
      have hs : ∀ i, 2 * |v i| < (SequenceAverages.N0 G.T : ℤ) := fun i => by have := hv i; omega
      have hs' : ∀ i, 2 * |v i| < (SequenceAverages.N0 G.T' : ℤ) := fun i => by have := hv i; omega
      rw [← G.τ.map_ofs hcX (hbox v hv).1 hs hs', GridMap.transportF1_apply]
      exact G.τ.transportL_map_mem (B μ) (hbox v hv).1 (hbox v hv).1) (by
      rw [e1]
      exact or_iff_not_imp_left.2 fun hσ v hv => G.box_good hq hc
        (ρ := ((G.S.L ^ (G.mw + (q.1 : ℕ)) : ℕ) : ℤ) -
        ((radL (SequenceAverages.hS G.T) c.1.1 0 : ℕ) : ℤ)) (by omega) (by omega) hσ
        (fun l hl => by have := G.radL_read_add hjl hl; omega) hv
        (G.lbondL_box_scale hq c hv)) 0 (fun i => by simp) c.1.2.2
  refine (congrArg (fun z => MultiscaleAverages.Qcomp (SequenceAverages.hS G.T') G.T'.mT G.T'.k (fun _ => True)
    (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) U' c.1.1 (G.τ.transportF1 G.X B) (G.τ.σ c.1.2.2) z) (ofs_zero _)).symm.trans
    (key.trans ?_)
  exact congrArg (fun z => MultiscaleAverages.Qcomp (SequenceAverages.hS G.T) G.T.mT G.T.k (fun _ => True)
    (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) U c.1.1 B c.1.2.2 z) (ofs_zero _)

end WGrid

namespace WGrid

variable (G : WGrid)

/-- **The domains of the index above `n` of the local sequence of the image cube are empty.** -/
lemma Ωl_empty' (q : Cube G.T G.hM G.hR) (hj' : (q.1 : ℕ) ≤ G.T'.k) (hqn : (q.1 : ℕ) ≤ G.n) {i : ℕ}
    (hi : G.n < i) : (G.DL' q hj').Ωl i = ∅ := by
  refine Set.eq_empty_of_subset_empty (((G.DL' q hj').Ωl_subset_tgt (by omega)).trans ?_)
  rcases Nat.lt_or_ge ((q.1 : ℕ) + 1) i with h | h
  · rw [(G.DL' q hj').tgt_gt (by show (q.1 : ℕ) + 1 < i; omega)]
  · have hi1 : i = (G.DL' q hj').j + 1 := by show i = (q.1 : ℕ) + 1; omega
    rw [hi1, (G.DL' q hj').tgt_succ]
    have e : G.T'.Ω ((q.1 : ℕ) + 1) = ∅ := by
      show (walkSeq G.S' G.n G.mw G.hmw' G.hC').Ω _ = _
      rw [walkSeq_Ω, oldSeq_Ω_gt G.S' (by omega)]
      rfl
    intro z hz
    have h2 : z ∈ G.T'.Ω ((q.1 : ℕ) + 1) := hz.2
    rw [e] at h2
    exact h2

/-- The bonds of the layers of the local sequence of the image cube have the scales at most `n`. -/
lemma lbondL_le' (q : Cube G.T G.hM G.hR) (hj' : (q.1 : ℕ) ≤ G.T'.k) (hqn : (q.1 : ℕ) ≤ G.n)
    (c' : LBond (G.DL' q hj').toSeqDom) : c'.1.1 ≤ G.n := by
  obtain ⟨-, -, hΩ, -, -⟩ := c'.property
  by_contra hgt
  push Not at hgt
  have e : (G.DL' q hj').toSeqDom.Ω c'.1.1 = ∅ := G.Ωl_empty' q hj' hqn hgt
  rw [e] at hΩ
  rcases hΩ with h | h <;> exact absurd h (Set.notMem_empty _)

/-- The bonds of the layers of the local sequence of `τ□` have scales at most one above the level of `□`. -/
lemma lbondL_le_lev' (q : Cube G.T G.hM G.hR) (hj' : (q.1 : ℕ) ≤ G.T'.k) (c' : LBond (G.DL' q hj').toSeqDom) :
    c'.1.1 ≤ (q.1 : ℕ) + 1 := by
  obtain ⟨-, -, hΩ, -, -⟩ := c'.property
  by_contra hgt
  push Not at hgt
  have e : (G.DL' q hj').toSeqDom.Ω c'.1.1 = ∅ :=
    Set.eq_empty_of_subset_empty (((G.DL' q hj').Ωl_subset_tgt (by omega)).trans
      (by rw [(G.DL' q hj').tgt_gt (by show (q.1 : ℕ) + 1 < c'.1.1; omega)]))
  rw [e] at hΩ
  rcases hΩ with h | h <;> exact absurd h (Set.notMem_empty _)

/-- **The bond of the layers of the local sequence of `□` over a bond of that of `τ□`** whose initial site is the
image of a site `w` within `ρ_B - P` of the centre: `(j, w, σ⁻¹(μ))`. -/
def mkBondL {U : Config N (SequenceAverages.N0 G.T)} {U' : Config N (SequenceAverages.N0 G.T')}
    {q : Cube G.T G.hM G.hR} (hq : G.CubeOK U U' q) (c' : LBond (G.DL' q (G.hjT' hq)).toSeqDom)
    {w : Site (SequenceAverages.N0 G.T)} (hw : G.NearC q ((G.ρB q.1 : ℤ) - ((G.S.L ^ (G.mw + (q.1 : ℕ)) : ℕ) : ℤ)) w)
    (he : initialFine (G.DL' q (G.hjT' hq)).toSeqDom c' = G.τ.map w) : LBond (G.DL q (G.hjT hq)).toSeqDom :=
  ⟨(c'.1.1, G.T.ef w, G.τ.σ.symm c'.1.2.2), by
    obtain ⟨hk1, -, hΩ, hn1, hn2⟩ := c'.property
    have hj := G.lbondL_le_lev' q (G.hjT' hq) c'
    have hqn := hq.2.2.1
    obtain ⟨h0, h1, hwX, -, hτ⟩ := G.step_near hq hw hj (G.τ.σ.symm c'.1.2.2)
    rw [Equiv.apply_symm_apply] at hτ
    have e0' : c'.1.2.1 = G.T'.ef (G.τ.map w) := by
      rw [← he]; exact (ef_initialFine (G.DL' q (G.hjT' hq)).toSeqDom c').symm
    have e1' : c'.1.2.1 + step (G.DL' q (G.hjT' hq)).toSeqDom c'.1.1 c'.1.2.2 =
        G.T'.ef (G.τ.map (ofs w (Pi.single (G.τ.σ.symm c'.1.2.2) ((G.S.L ^ c'.1.1 : ℕ) : ℤ)))) := by
      rw [e0', hτ]
      exact (ef_ofs_single G.T' G.hL _ _ _).symm
    have e1 : G.T.ef w + step (G.DL q (G.hjT hq)).toSeqDom c'.1.1 (G.τ.σ.symm c'.1.2.2) =
        G.T.ef (ofs w (Pi.single (G.τ.σ.symm c'.1.2.2) ((G.S.L ^ c'.1.1 : ℕ) : ℤ))) := (ef_ofs_single G.T rfl _ _ _).symm
    have hd0 := G.locDom_iff hq h0
    have hd1 := G.locDom_iff hq h1
    have hlat' : InLat G.T'.L c'.1.1 (G.τ.map w) := he ▸ initialFine_inLat _ c'
    have hlat : InLat G.T.L c'.1.1 w := by
      refine G.τ.inLat_of_map rfl (pow_dvd_pow _ (by show c'.1.1 ≤ G.mw + G.n + 1; omega)) ?_ ?_ G.hL hwX hlat'
      · have h5 : c'.1.1 ≤ G.T.mT + G.T.k := by
          have := G.hjk; have := G.hk; have : c'.1.1 ≤ G.S'.k := hk1; show c'.1.1 ≤ G.S.mT + G.S.k; omega
        rw [SequenceAverages.N0_eq]
        exact Dvd.dvd.mul_left (pow_dvd_pow _ h5) _
      · have h5 : c'.1.1 ≤ G.T'.mT + G.T'.k := by
          have : c'.1.1 ≤ G.S'.k := hk1; show c'.1.1 ≤ G.S'.mT + G.S'.k; omega
        have hdv : ∀ jj, jj ≤ G.T'.mT + G.T'.k → G.T.L ^ jj ∣ SequenceAverages.N0 G.T' := fun jj h => by
          rw [SequenceAverages.N0_eq, show G.T'.L = G.T.L from G.hL]
          exact Dvd.dvd.mul_left (pow_dvd_pow _ h) _
        exact hdv _ h5
    refine ⟨by have := G.hk; have : c'.1.1 ≤ G.S'.k := hk1; show c'.1.1 ≤ G.S.k; omega,
      G.T.ef_mem_TL_of hlat, ?_, ?_, ?_⟩
    · rcases hΩ with h | h
      · exact Or.inl ((hd0 c'.1.1).1 (e0' ▸ h))
      · refine Or.inr ?_
        rw [e1]
        exact (hd1 c'.1.1).1 (e1' ▸ h)
    · exact fun h => hn1 (e0' ▸ (hd0 (c'.1.1 + 1)).2 h)
    · intro h
      rw [e1] at h
      exact hn2 (e1' ▸ (hd1 (c'.1.1 + 1)).2 h)⟩

lemma initialFine_mkBondL {U : Config N (SequenceAverages.N0 G.T)} {U' : Config N (SequenceAverages.N0 G.T')}
    {q : Cube G.T G.hM G.hR} (hq : G.CubeOK U U' q) (c' : LBond (G.DL' q (G.hjT' hq)).toSeqDom)
    {w : Site (SequenceAverages.N0 G.T)} (hw : G.NearC q ((G.ρB q.1 : ℤ) - ((G.S.L ^ (G.mw + (q.1 : ℕ)) : ℕ) : ℤ)) w)
    (he : initialFine (G.DL' q (G.hjT' hq)).toSeqDom c' = G.τ.map w) :
    initialFine (G.DL q (G.hjT hq)).toSeqDom (G.mkBondL hq c' hw he) = w :=
  SequenceAverages.crd_zero_emb (G.DL q (G.hjT hq)).toSeqDom w

/-- **A bond of the layers of the local sequence of `τ□` over a site near the centre is an image.** -/
lemma lbMapL_mkBondL {U : Config N (SequenceAverages.N0 G.T)} {U' : Config N (SequenceAverages.N0 G.T')}
    {q : Cube G.T G.hM G.hR} (hq : G.CubeOK U U' q) (c' : LBond (G.DL' q (G.hjT' hq)).toSeqDom)
    {w : Site (SequenceAverages.N0 G.T)} (hw : G.NearC q ((G.ρB q.1 : ℤ) - ((G.S.L ^ (G.mw + (q.1 : ℕ)) : ℕ) : ℤ)) w)
    (he : initialFine (G.DL' q (G.hjT' hq)).toSeqDom c' = G.τ.map w) :
    G.lbMapL hq (G.mkBondL hq c' hw he) (by rw [G.initialFine_mkBondL]; exact hw) = c' := by
  refine Subtype.ext (Prod.ext rfl (Prod.ext ?_ (G.τ.σ.apply_symm_apply c'.1.2.2)))
  show G.T'.ef (G.τ.map (initialFine (G.DL q (G.hjT hq)).toSeqDom (G.mkBondL hq c' hw he))) = c'.1.2.1
  rw [G.initialFine_mkBondL, ← he]
  exact ef_initialFine (G.DL' q (G.hjT' hq)).toSeqDom c'

end WGrid

namespace WGrid

variable (G : WGrid)

/-- `ofs (ofs y v) (-v) = y`. -/
lemma ofs_ofs_neg' {m : ℕ} [NeZero m] (y : Site m) (v : Fin 4 → ℤ) : ofs (ofs y v) (-v) = y := by
  rw [ofs_ofs, add_neg_cancel, ofs_zero]

/-- A site from which an offset `v`, `|v| ≤ b`, leads within `a` of the centre lies within `a + b`. -/
lemma near_of_ofs (q : Cube G.T G.hM G.hR) {y : Site (SequenceAverages.N0 G.T)} {v : Fin 4 → ℤ} {a b : ℤ}
    (hz : G.NearC q a (ofs y v)) (hv : ∀ i, |v i| ≤ b) (hab : 2 * (a + b) < (SequenceAverages.N0 G.T : ℤ)) :
    G.NearC q (a + b) y := by
  have hv' : ∀ i, |(-v) i| ≤ b := fun i => by rw [Pi.neg_apply, abs_neg]; exact hv i
  have h2 := G.near_ofs q hz hv' hab
  rwa [ofs_ofs, add_neg_cancel, ofs_zero] at h2

/-- **`Q` of the local sequences commutes with the transports** on the `1`-forms which vanish outside the sites within
`R_d` of the centre of a cube with `CubeOK`, for `R_d + 2P ≤ ρ_B`. -/
theorem QseqL_transport [NeZero N] {U : Config N (SequenceAverages.N0 G.T)}
    {U' : Config N (SequenceAverages.N0 G.T')} {q : Cube G.T G.hM G.hR} (hq : G.CubeOK U U' q)
    (hρd : (G.Rd q.1 : ℤ) + 2 * ((G.S.L ^ (G.mw + (q.1 : ℕ)) : ℕ) : ℤ) ≤ G.ρB q.1)
    (B : Form1 N (SequenceAverages.N0 G.T)) (hB : ∀ μ x, B μ x ≠ 0 → G.NearC q (G.Rd q.1 : ℤ) x) :
    SequenceAverages.Qseq (G.DL' q (G.hjT' hq)).toSeqDom (fun _ => True)
        (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) U' (G.τ.transportF1 G.X B) =
      G.transportDL hq (SequenceAverages.Qseq (G.DL q (G.hjT hq)).toSeqDom (fun _ => True)
        (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) U B) := by
  have hNB := G.hNB _ hq.2.2.1
  have hNB' := G.hNB' _ hq.2.2.1
  have h3 := G.hρB3 _ hq.2.2.1
  have hTz : (SequenceAverages.N0 G.T : ℤ) = (SequenceAverages.N0 (walkSeq G.S G.n G.mw G.hmw G.hC) : ℤ) := rfl
  have hTz' : (SequenceAverages.N0 G.T' : ℤ) = (SequenceAverages.N0 (walkSeq G.S' G.n G.mw G.hmw' G.hC') : ℤ) := rfl
  have hP0 : (0 : ℤ) ≤ ((G.S.L ^ (G.mw + (q.1 : ℕ)) : ℕ) : ℤ) := by positivity
  have hRd0 : (0 : ℤ) ≤ (G.Rd q.1 : ℤ) := by positivity
  have hqn := hq.2.2.1
  have hradP : ∀ l, l ≤ (q.1 : ℕ) + 1 →
      ((radL (SequenceAverages.hS G.T) l 0 : ℕ) : ℤ) ≤ ((G.S.L ^ (G.mw + (q.1 : ℕ)) : ℕ) : ℤ) :=
    fun l hl => by exact_mod_cast G.radL_le_Pq1 hl
  funext c'
  by_cases hcase : ∃ c, ∃ hc : G.NearC q ((G.ρB q.1 : ℤ) - ((G.S.L ^ (G.mw + (q.1 : ℕ)) : ℕ) : ℤ))
      (initialFine (G.DL q (G.hjT hq)).toSeqDom c), G.lbMapL hq c hc = c' ∧
      G.NearC q ((G.Rd q.1 : ℤ) + ((G.S.L ^ (G.mw + (q.1 : ℕ)) : ℕ) : ℤ)) (initialFine (G.DL q (G.hjT hq)).toSeqDom c)
  · obtain ⟨c, hc, rfl, -⟩ := hcase
    rw [G.transportDL_map]
    exact G.QL_near hq B c hc
  -- the right side vanishes
  have hR : G.transportDL hq (SequenceAverages.Qseq (G.DL q (G.hjT hq)).toSeqDom (fun _ => True)
      (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) U B) c' = 0 := by
    by_cases hex : ∃ c, ∃ hc : G.NearC q ((G.ρB q.1 : ℤ) - ((G.S.L ^ (G.mw + (q.1 : ℕ)) : ℕ) : ℤ))
        (initialFine (G.DL q (G.hjT hq)).toSeqDom c), G.lbMapL hq c hc = c'
    · obtain ⟨c, hc, rfl⟩ := hex
      rw [G.transportDL_map]
      have hj := G.lbondL_le q (G.hjT hq) hqn c
      have hlat0 := initialFine_inLat (G.DL q (G.hjT hq)).toSeqDom c
      have e1 : upN (SequenceAverages.hS G.T) G.T.mT G.T.k c.1.1
          (SequenceAverages.crd (G.DL q (G.hjT hq)).toSeqDom c.1.1
            (G.T.ef (initialFine (G.DL q (G.hjT hq)).toSeqDom c))) = initialFine (G.DL q (G.hjT hq)).toSeqDom c :=
        upN_crd (G.DL q (G.hjT hq)).toSeqDom c.1.1 c.property.1 _ hlat0
      refine (Qseq_bond (G.DL q (G.hjT hq)).toSeqDom U B c).trans ?_
      refine Qcomp_zero_of_box (SequenceAverages.hS G.T) U B (G.n + 1) G.lev_small c.1.1 c.property.1
        (by omega) (SequenceAverages.crd (G.DL q (G.hjT hq)).toSeqDom c.1.1
          (G.T.ef (initialFine (G.DL q (G.hjT hq)).toSeqDom c))) (fun v hv μ => ?_) c.1.2.2
      rw [e1]
      by_contra hne
      have hz := hB μ _ hne
      have hvP : ∀ i, |v i| ≤ ((G.S.L ^ (G.mw + (q.1 : ℕ)) : ℕ) : ℤ) := fun i => by
        have := hv i
        have := hradP c.1.1 (G.lbondL_le_lev q (G.hjT hq) c)
        omega
      exact hcase ⟨c, hc, rfl, G.near_of_ofs q hz hvP (by omega)⟩
    · exact G.transportDL_nmem hq _ hex
  rw [hR]
  -- the left side vanishes
  have hj := G.lbondL_le' q (G.hjT' hq) hqn c'
  have hlat0 := initialFine_inLat (G.DL' q (G.hjT' hq)).toSeqDom c'
  have hkT' : c'.1.1 ≤ G.T'.k := c'.property.1
  have e1 : upN (SequenceAverages.hS G.T') G.T'.mT G.T'.k c'.1.1
      (SequenceAverages.crd (G.DL' q (G.hjT' hq)).toSeqDom c'.1.1
        (G.T'.ef (initialFine (G.DL' q (G.hjT' hq)).toSeqDom c'))) = initialFine (G.DL' q (G.hjT' hq)).toSeqDom c' :=
    upN_crd (G.DL' q (G.hjT' hq)).toSeqDom c'.1.1 hkT' _ hlat0
  refine (Qseq_bond (G.DL' q (G.hjT' hq)).toSeqDom U' (G.τ.transportF1 G.X B) c').trans ?_
  refine Qcomp_zero_of_box (SequenceAverages.hS G.T') U' (G.τ.transportF1 G.X B) (G.n + 1) G.lev_small'' c'.1.1
    hkT' (by omega) (SequenceAverages.crd (G.DL' q (G.hjT' hq)).toSeqDom c'.1.1
      (G.T'.ef (initialFine (G.DL' q (G.hjT' hq)).toSeqDom c'))) (fun v hv μ' => ?_) c'.1.2.2
  obtain ⟨μ, rfl⟩ := G.τ.σ.surjective μ'
  rw [e1, GridMap.transportF1_apply]
  by_contra hne
  have hex : ∃ z, z ∈ G.X ∩ G.X ∧ G.τ.map z = ofs (initialFine (G.DL' q (G.hjT' hq)).toSeqDom c') v := by
    by_contra hn
    exact hne (G.τ.transportL_nmem (B μ) hn)
  obtain ⟨z, ⟨hzX, -⟩, hzv⟩ := hex
  have hBz : B μ z ≠ 0 := by
    intro h0
    apply hne
    have h1 : G.τ.transportL G.X (B μ) (G.τ.map z) = B μ z := G.τ.transportL_map_mem (B μ) hzX hzX
    exact (congrArg (G.τ.transportL G.X (B μ)) hzv).symm.trans (h1.trans h0)
  have hz := hB μ z hBz
  have hvP : ∀ i, |v i| ≤ ((G.S.L ^ (G.mw + (q.1 : ℕ)) : ℕ) : ℤ) := fun i => by
    have := hv i
    have : ((radL (SequenceAverages.hS G.T') c'.1.1 0 : ℕ) : ℤ) ≤ ((G.S.L ^ (G.mw + (q.1 : ℕ)) : ℕ) : ℤ) := by
      rw [G.hS_eq]
      exact hradP c'.1.1 (G.lbondL_le_lev' q (G.hjT' hq) c')
    omega
  have hv' : ∀ i, |(-(v ∘ G.τ.σ)) i| ≤ ((G.S.L ^ (G.mw + (q.1 : ℕ)) : ℕ) : ℤ) := fun i => by
    rw [Pi.neg_apply, abs_neg]; exact hvP _
  have hw2 := G.near_ofs q hz hv' (by omega)
  have hwX := (G.box_gen hq hz (r := ((G.S.L ^ (G.mw + (q.1 : ℕ)) : ℕ) : ℤ)) (by omega) (-(v ∘ G.τ.σ)) hv').1
  have hs : ∀ i, 2 * |(-(v ∘ G.τ.σ)) i| < (SequenceAverages.N0 G.T : ℤ) := fun i => by have := hv' i; omega
  have hs' : ∀ i, 2 * |(-(v ∘ G.τ.σ)) i| < (SequenceAverages.N0 G.T' : ℤ) := fun i => by have := hv' i; omega
  have hτw : initialFine (G.DL' q (G.hjT' hq)).toSeqDom c' = G.τ.map (ofs z (-(v ∘ G.τ.σ))) := by
    have e2 : (-(v ∘ G.τ.σ)) ∘ G.τ.σ.symm = -v := by
      funext i; exact congrArg (fun j => -v j) (G.τ.σ.apply_symm_apply i)
    refine Eq.symm ((G.τ.map_ofs hzX hwX hs hs').trans ?_)
    rw [e2, hzv]
    exact ofs_ofs_neg' _ _
  have hwn : G.NearC q ((G.ρB q.1 : ℤ) - ((G.S.L ^ (G.mw + (q.1 : ℕ)) : ℕ) : ℤ)) (ofs z (-(v ∘ G.τ.σ))) :=
    fun i => (hw2 i).trans (by omega)
  refine hcase ⟨G.mkBondL hq c' hwn hτw, by rw [G.initialFine_mkBondL]; exact hwn,
    G.lbMapL_mkBondL hq c' hwn hτw, ?_⟩
  rw [G.initialFine_mkBondL]
  exact hw2

end WGrid

namespace WGrid

variable (G : WGrid)

/-- The spacings of a bond of the local sequence and of its image agree. -/
lemma ac_lbMapL {U : Config N (SequenceAverages.N0 G.T)} {U' : Config N (SequenceAverages.N0 G.T')}
    {q : Cube G.T G.hM G.hR} (hq : G.CubeOK U U' q) (c : LBond (G.DL q (G.hjT hq)).toSeqDom)
    (hc : G.NearC q ((G.ρB q.1 : ℤ) - ((G.S.L ^ (G.mw + (q.1 : ℕ)) : ℕ) : ℤ)) (initialFine (G.DL q (G.hjT hq)).toSeqDom c)) :
    (G.lbMapL hq c hc).ac = c.ac := by
  show sp G.S'.L G.S'.k c.1.1 = sp G.S.L G.S.k c.1.1
  rw [G.hL, G.hk]

/-- **`Q` of a form supported within `R_d` of the centre vanishes at the bonds with their initial site beyond
`R_d + P`.** -/
lemma QseqL_supp [NeZero N] {U : Config N (SequenceAverages.N0 G.T)} {U' : Config N (SequenceAverages.N0 G.T')}
    {q : Cube G.T G.hM G.hR} (hq : G.CubeOK U U' q) (B : Form1 N (SequenceAverages.N0 G.T))
    (hB : ∀ μ x, B μ x ≠ 0 → G.NearC q (G.Rd q.1 : ℤ) x) (c : LBond (G.DL q (G.hjT hq)).toSeqDom)
    (hc : SequenceAverages.Qseq (G.DL q (G.hjT hq)).toSeqDom (fun _ => True)
      (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) U B c ≠ 0) :
    G.NearC q ((G.Rd q.1 : ℤ) + ((G.S.L ^ (G.mw + (q.1 : ℕ)) : ℕ) : ℤ)) (initialFine (G.DL q (G.hjT hq)).toSeqDom c) := by
  have hNB := G.hNB _ hq.2.2.1
  have h3 := G.hρB3 _ hq.2.2.1
  have hρ := G.hρB _ hq.2.2.1
  have hTz : (SequenceAverages.N0 G.T : ℤ) = (SequenceAverages.N0 (walkSeq G.S G.n G.mw G.hmw G.hC) : ℤ) := rfl
  have hR0 : (0 : ℤ) ≤ (G.R q.1 : ℤ) := by positivity
  by_contra hfar
  apply hc
  have hj := G.lbondL_le q (G.hjT hq) hq.2.2.1 c
  have hlat0 := initialFine_inLat (G.DL q (G.hjT hq)).toSeqDom c
  have e1 : upN (SequenceAverages.hS G.T) G.T.mT G.T.k c.1.1
      (SequenceAverages.crd (G.DL q (G.hjT hq)).toSeqDom c.1.1
        (G.T.ef (initialFine (G.DL q (G.hjT hq)).toSeqDom c))) = initialFine (G.DL q (G.hjT hq)).toSeqDom c :=
    upN_crd (G.DL q (G.hjT hq)).toSeqDom c.1.1 c.property.1 _ hlat0
  refine (Qseq_bond (G.DL q (G.hjT hq)).toSeqDom U B c).trans ?_
  refine Qcomp_zero_of_box (SequenceAverages.hS G.T) U B (G.n + 1) G.lev_small c.1.1 c.property.1
    (by omega) (SequenceAverages.crd (G.DL q (G.hjT hq)).toSeqDom c.1.1
      (G.T.ef (initialFine (G.DL q (G.hjT hq)).toSeqDom c))) (fun v hv μ => ?_) c.1.2.2
  rw [e1]
  by_contra hne
  have hz := hB μ _ hne
  have hvP : ∀ i, |v i| ≤ ((G.S.L ^ (G.mw + (q.1 : ℕ)) : ℕ) : ℤ) := fun i => by
    have := hv i
    have : ((radL (SequenceAverages.hS G.T) c.1.1 0 : ℕ) : ℤ) ≤ ((G.S.L ^ (G.mw + (q.1 : ℕ)) : ℕ) : ℤ) := by
      exact_mod_cast G.radL_le_Pq1 (G.lbondL_le_lev q (G.hjT hq) c)
    omega
  exact hfar (G.near_of_ofs q hz hvP (by omega))

/-- **A multiplication of the data by weights which agree at the bonds and their images.** -/
lemma mulWL_transport {U : Config N (SequenceAverages.N0 G.T)} {U' : Config N (SequenceAverages.N0 G.T')}
    {q : Cube G.T G.hM G.hR} (hq : G.CubeOK U U' q) (w : LBond (G.DL q (G.hjT hq)).toSeqDom → ℂ)
    (w' : LBond (G.DL' q (G.hjT' hq)).toSeqDom → ℂ)
    (hw : ∀ c (hc : G.NearC q ((G.ρB q.1 : ℤ) - ((G.S.L ^ (G.mw + (q.1 : ℕ)) : ℕ) : ℤ))
      (initialFine (G.DL q (G.hjT hq)).toSeqDom c)), w' (G.lbMapL hq c hc) = w c)
    (ν : LBond (G.DL q (G.hjT hq)).toSeqDom → Matrix (Fin N) (Fin N) ℂ) :
    ConcretePairing.mulW w' (G.transportDL hq ν) = G.transportDL hq (ConcretePairing.mulW w ν) := by
  funext c'
  show w' c' • G.transportDL hq ν c' = _
  by_cases hex : ∃ c, ∃ hc : G.NearC q ((G.ρB q.1 : ℤ) - ((G.S.L ^ (G.mw + (q.1 : ℕ)) : ℕ) : ℤ))
      (initialFine (G.DL q (G.hjT hq)).toSeqDom c), G.lbMapL hq c hc = c'
  · obtain ⟨c, hc, rfl⟩ := hex
    rw [G.transportDL_map, G.transportDL_map, hw c hc]
    rfl
  · rw [G.transportDL_nmem _ _ hex, G.transportDL_nmem _ _ hex, smul_zero]

/-- **The pairing of transported data on the bonds of the layers of the local sequences.** -/
lemma pairLBL_transport [NeZero N] {U : Config N (SequenceAverages.N0 G.T)} {U' : Config N (SequenceAverages.N0 G.T')}
    {q : Cube G.T G.hM G.hR} (hq : G.CubeOK U U' q)
    (ν g : LBond (G.DL q (G.hjT hq)).toSeqDom → Matrix (Fin N) (Fin N) ℂ)
    (g' : LBond (G.DL' q (G.hjT' hq)).toSeqDom → Matrix (Fin N) (Fin N) ℂ)
    (hν : ∀ c, ν c ≠ 0 → G.NearC q ((G.ρB q.1 : ℤ) - ((G.S.L ^ (G.mw + (q.1 : ℕ)) : ℕ) : ℤ))
      (initialFine (G.DL q (G.hjT hq)).toSeqDom c))
    (hg : ∀ c (hc : G.NearC q ((G.ρB q.1 : ℤ) - ((G.S.L ^ (G.mw + (q.1 : ℕ)) : ℕ) : ℤ))
      (initialFine (G.DL q (G.hjT hq)).toSeqDom c)), g' (G.lbMapL hq c hc) = g c) :
    SequenceIndex.pairLB (G.DL' q (G.hjT' hq)).toSeqDom N (G.transportDL hq ν) g' =
      SequenceIndex.pairLB (G.DL q (G.hjT hq)).toSeqDom N ν g := by
  rw [WalkFamilies.pairLB_apply', WalkFamilies.pairLB_apply']
  symm
  refine Finset.sum_bij_ne_zero (fun c _ hne => G.lbMapL hq c (hν c fun h0 => hne (by rw [h0]; simp [ntr])))
    (fun _ _ _ => Finset.mem_univ _) (fun c₁ _ _ c₂ _ _ h => G.lbMapL_inj hq _ _ h) (fun c' _ hne => ?_)
    (fun c _ hne => ?_)
  · have hν' : G.transportDL hq ν c' ≠ 0 := fun h0 => hne (by rw [h0]; simp [ntr])
    have hex : ∃ c, ∃ hc : G.NearC q ((G.ρB q.1 : ℤ) - ((G.S.L ^ (G.mw + (q.1 : ℕ)) : ℕ) : ℤ))
        (initialFine (G.DL q (G.hjT hq)).toSeqDom c), G.lbMapL hq c hc = c' := by
      by_contra hn
      exact hν' (G.transportDL_nmem hq ν hn)
    obtain ⟨c, hc, rfl⟩ := hex
    rw [G.transportDL_map] at hν'
    refine ⟨c, Finset.mem_univ _, fun h0 => hne ?_, rfl⟩
    rw [G.ac_lbMapL, G.transportDL_map, hg c hc]
    exact h0
  · rw [G.ac_lbMapL, G.transportDL_map, hg]

end WGrid

namespace WGrid

variable (G : WGrid)

/-- **`Q^*` of the local sequences commutes with the transports** on the data which vanish outside the bonds with
their initial site within `ρ_B - P` of the centre of a cube with `CubeOK`. -/
theorem QseqStarL_transport [NeZero N] {U : Config N (SequenceAverages.N0 G.T)}
    {U' : Config N (SequenceAverages.N0 G.T')} {q : Cube G.T G.hM G.hR} (hq : G.CubeOK U U' q)
    (ν : LBond (G.DL q (G.hjT hq)).toSeqDom → Matrix (Fin N) (Fin N) ℂ)
    (hν : ∀ c, ν c ≠ 0 → G.NearC q ((G.ρB q.1 : ℤ) - ((G.S.L ^ (G.mw + (q.1 : ℕ)) : ℕ) : ℤ))
      (initialFine (G.DL q (G.hjT hq)).toSeqDom c)) :
    SequenceAverages.QseqStar (G.DL' q (G.hjT' hq)).toSeqDom (fun _ => True)
        (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) U' (G.transportDL hq ν) =
      G.τ.transportF1 G.X (SequenceAverages.QseqStar (G.DL q (G.hjT hq)).toSeqDom (fun _ => True)
        (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) U ν) := by
  have hNB := G.hNB _ hq.2.2.1
  have hNB' := G.hNB' _ hq.2.2.1
  have h3 := G.hρB3 _ hq.2.2.1
  have hTz : (SequenceAverages.N0 G.T : ℤ) = (SequenceAverages.N0 (walkSeq G.S G.n G.mw G.hmw G.hC) : ℤ) := rfl
  have hTz' : (SequenceAverages.N0 G.T' : ℤ) = (SequenceAverages.N0 (walkSeq G.S' G.n G.mw G.hmw' G.hC') : ℤ) := rfl
  have hqn := hq.2.2.1
  funext i' x'
  obtain ⟨i, rfl⟩ := G.τ.σ.surjective i'
  ext a b
  refine (WalkFamilies.QseqStar_entry (S := (G.DL' q (G.hjT' hq)).toSeqDom) U' (G.transportDL hq ν) (G.τ.σ i) x' a b).trans ?_
  refine Eq.trans ?_ (congrFun (congrFun (congrFun (GridMap.transportF1_apply G.τ G.X _ i) x') a) b).symm
  by_cases hx' : ∃ x, x ∈ G.X ∩ G.X ∧ G.τ.map x = x'
  · obtain ⟨x, ⟨hx, -⟩, rfl⟩ := hx'
    refine Eq.trans ?_ ((congrArg (fun M : Matrix (Fin N) (Fin N) ℂ => M a b)
      (G.τ.transportL_map_mem _ hx hx)).symm)
    refine Eq.trans ?_ (WalkFamilies.QseqStar_entry (S := (G.DL q (G.hjT hq)).toSeqDom) U ν i x a b).symm
    have hp := G.pairLBL_transport hq ν
      (SequenceAverages.Qseq (G.DL q (G.hjT hq)).toSeqDom (fun _ => True)
        (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) U (SFBounds.sgl G.T i x (Matrix.single b a 1)))
      (SequenceAverages.Qseq (G.DL' q (G.hjT' hq)).toSeqDom (fun _ => True)
        (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) U' (SFBounds.sgl G.T' (G.τ.σ i) (G.τ.map x) (Matrix.single b a 1)))
      hν fun c hc => by
        rw [← G.sgl_transport i hx]
        exact G.QL_near hq _ c hc
    have ha : ((SequenceAverages.a0 (G.DL' q (G.hjT' hq)).toSeqDom : ℝ) : ℂ) =
        ((SequenceAverages.a0 (G.DL q (G.hjT hq)).toSeqDom : ℝ) : ℂ) := G.a0_eq
    rw [ha]
    exact congrArg (fun t => (N : ℂ) * ((((SequenceAverages.a0 (G.DL q (G.hjT hq)).toSeqDom : ℝ) : ℂ) ^ 4)⁻¹ * t)) hp
  · refine Eq.trans ?_ ((congrArg (fun M : Matrix (Fin N) (Fin N) ℂ => M a b) (G.τ.transportL_nmem _ hx')).symm)
    have hp : SequenceIndex.pairLB (G.DL' q (G.hjT' hq)).toSeqDom N (G.transportDL hq ν)
        (SequenceAverages.Qseq (G.DL' q (G.hjT' hq)).toSeqDom (fun _ => True)
          (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) U'
          (SFBounds.sgl (G.DL' q (G.hjT' hq)).toSeqDom (G.τ.σ i) x' (Matrix.single b a 1))) = 0 := by
      rw [G.pairLBL_transport hq ν 0 _ hν fun c hc => ?_, map_zero]
      -- `Q'` of the concentrated form vanishes at the images of the bonds near the centre
      have hj := G.lbondL_le q (G.hjT hq) hqn c
      have hlat' := G.lbondL_inLat' hq c hc
      have hkT' : c.1.1 ≤ G.T'.k := by
        have := G.hk; have : c.1.1 ≤ G.S.k := c.property.1; show c.1.1 ≤ G.S'.k; omega
      have e2 : upN (SequenceAverages.hS G.T') G.T'.mT G.T'.k c.1.1
          (SequenceAverages.crd (G.DL' q (G.hjT' hq)).toSeqDom c.1.1
            (G.T'.ef (G.τ.map (initialFine (G.DL q (G.hjT hq)).toSeqDom c)))) =
          G.τ.map (initialFine (G.DL q (G.hjT hq)).toSeqDom c) :=
        upN_crd (G.DL' q (G.hjT' hq)).toSeqDom c.1.1 hkT' _ hlat'
      have hrad : ((radL (SequenceAverages.hS G.T) c.1.1 0 : ℕ) : ℤ) ≤ ((G.S.L ^ (G.mw + (q.1 : ℕ)) : ℕ) : ℤ) := by
        exact_mod_cast G.radL_le_Pq1 (G.lbondL_le_lev q (G.hjT hq) c)
      have hr0 : (0 : ℤ) ≤ ((radL (SequenceAverages.hS G.T) c.1.1 0 : ℕ) : ℤ) := by positivity
      have hbox := G.box_gen hq hc (r := ((radL (SequenceAverages.hS G.T) c.1.1 0 : ℕ) : ℤ)) (by omega)
      have hcX : initialFine (G.DL q (G.hjT hq)).toSeqDom c ∈ G.X := (G.step_near hq hc (G.lbondL_le_lev q (G.hjT hq) c) 0).2.2.1
      refine (Qseq_bond (G.DL' q (G.hjT' hq)).toSeqDom U' _ (G.lbMapL hq c hc)).trans ?_
      rw [G.initialFine_lbMapL hq c hc]
      refine Qcomp_zero_of_box (SequenceAverages.hS G.T') U' _ (G.n + 1) G.lev_small'' c.1.1 hkT' (by omega)
        (SequenceAverages.crd (G.DL' q (G.hjT' hq)).toSeqDom c.1.1
          (G.T'.ef (G.τ.map (initialFine (G.DL q (G.hjT hq)).toSeqDom c)))) (fun v hv μ => ?_) (G.τ.σ c.1.2.2)
      rw [e2]
      have hv0 : ∀ i, |v i| ≤ ((radL (SequenceAverages.hS G.T) c.1.1 0 : ℕ) : ℤ) := by rwa [← G.hS_eq]
      have hs : ∀ j, 2 * |v j| < (SequenceAverages.N0 G.T : ℤ) := fun j => by have := hv0 j; omega
      have hs' : ∀ j, 2 * |v j| < (SequenceAverages.N0 G.T' : ℤ) := fun j => by have := hv0 j; omega
      have hwX := (hbox (v ∘ G.τ.σ) fun i => hv0 _).1
      have e3 : (v ∘ G.τ.σ) ∘ G.τ.σ.symm = v := by rw [Function.comp_assoc, Equiv.self_comp_symm, Function.comp_id]
      have hm := G.τ.map_ofs hcX hwX (fun j => hs _) (fun j => hs' _)
      rw [e3] at hm
      have hne : ¬ (μ = G.τ.σ i ∧ G.τ.map (ofs (initialFine (G.DL q (G.hjT hq)).toSeqDom c) (v ∘ G.τ.σ)) = x') := by
        rintro ⟨-, h⟩
        exact hx' ⟨_, ⟨hwX, hwX⟩, h⟩
      have hne' : ¬ (μ = G.τ.σ i ∧ ofs (G.τ.map (initialFine (G.DL q (G.hjT hq)).toSeqDom c)) v = x') := by
        rintro ⟨h1, h2⟩
        exact hne ⟨h1, hm.trans h2⟩
      exact ite_eq_right_of_eq_false _ _ (eq_false hne')
    refine (congrArg (fun t => (N : ℂ) * ((((SequenceAverages.a0 (G.DL' q (G.hjT' hq)).toSeqDom : ℝ) : ℂ) ^ 4)⁻¹ * t))
      hp).trans ?_
    simp

/-- **The constraint operator `Q^*𝖺Q` of the local sequences commutes with the transport on `X`** on the `1`-forms
which vanish outside the sites within `R_d` of the centre of a cube with `CubeOK`, for `R_d + 2P ≤ ρ_B`. -/
theorem constraintOpL_transport [NeZero N] {U : Config N (SequenceAverages.N0 G.T)}
    {U' : Config N (SequenceAverages.N0 G.T')} {q : Cube G.T G.hM G.hR} (hq : G.CubeOK U U' q)
    (hρd : (G.Rd q.1 : ℤ) + 2 * ((G.S.L ^ (G.mw + (q.1 : ℕ)) : ℕ) : ℤ) ≤ G.ρB q.1) (aa : ℂ)
    (B : Form1 N (SequenceAverages.N0 G.T)) (hB : ∀ μ x, B μ x ≠ 0 → G.NearC q (G.Rd q.1 : ℤ) x) :
    SequenceAverages.constraintOp (G.DL' q (G.hjT' hq)).toSeqDom (fun _ => True)
        (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) U' aa (G.τ.transportF1 G.X B) =
      G.τ.transportF1 G.X (SequenceAverages.constraintOp (G.DL q (G.hjT hq)).toSeqDom (fun _ => True)
        (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) U aa B) := by
  show SequenceAverages.QseqStar (G.DL' q (G.hjT' hq)).toSeqDom (fun _ => True)
      (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) U'
      (ConcretePairing.mulW (fun c : LBond (G.DL' q (G.hjT' hq)).toSeqDom => aa * (((c.ac : ℝ) : ℂ) ^ 2)⁻¹)
        (SequenceAverages.Qseq (G.DL' q (G.hjT' hq)).toSeqDom (fun _ => True)
          (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) U' (G.τ.transportF1 G.X B))) =
    G.τ.transportF1 G.X (SequenceAverages.QseqStar (G.DL q (G.hjT hq)).toSeqDom (fun _ => True)
      (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) U
      (ConcretePairing.mulW (fun c : LBond (G.DL q (G.hjT hq)).toSeqDom => aa * (((c.ac : ℝ) : ℂ) ^ 2)⁻¹)
        (SequenceAverages.Qseq (G.DL q (G.hjT hq)).toSeqDom (fun _ => True)
          (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) U B)))
  refine (congrArg (fun ν => SequenceAverages.QseqStar (G.DL' q (G.hjT' hq)).toSeqDom (fun _ => True)
      (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) U'
      (ConcretePairing.mulW (fun c : LBond (G.DL' q (G.hjT' hq)).toSeqDom => aa * (((c.ac : ℝ) : ℂ) ^ 2)⁻¹) ν))
    (G.QseqL_transport hq hρd B hB)).trans ?_
  refine (congrArg (SequenceAverages.QseqStar (G.DL' q (G.hjT' hq)).toSeqDom (fun _ => True)
      (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) U')
    (G.mulWL_transport hq (fun c : LBond (G.DL q (G.hjT hq)).toSeqDom => aa * (((c.ac : ℝ) : ℂ) ^ 2)⁻¹)
      (fun c : LBond (G.DL' q (G.hjT' hq)).toSeqDom => aa * (((c.ac : ℝ) : ℂ) ^ 2)⁻¹)
      (fun c hc => by show aa * ((((G.lbMapL hq c hc).ac : ℝ) : ℂ) ^ 2)⁻¹ = aa * (((c.ac : ℝ) : ℂ) ^ 2)⁻¹
                      rw [G.ac_lbMapL])
      (SequenceAverages.Qseq (G.DL q (G.hjT hq)).toSeqDom (fun _ => True)
        (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) U B))).trans ?_
  refine G.QseqStarL_transport hq _ fun c hc => ?_
  have h0 : SequenceAverages.Qseq (G.DL q (G.hjT hq)).toSeqDom (fun _ => True)
      (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) U B c ≠ 0 := fun h0 => hc (by
    change (_ : ℂ) • SequenceAverages.Qseq (G.DL q (G.hjT hq)).toSeqDom (fun _ => True)
      (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) U B c = (0 : Matrix (Fin N) (Fin N) ℂ)
    rw [h0, smul_zero])
  have h1 := G.QseqL_supp hq B hB c h0
  exact fun i => (h1 i).trans (by omega)

end WGrid

end GridMaps
end CoreLean
