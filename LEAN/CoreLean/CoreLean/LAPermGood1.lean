module

public import CoreLean.GridGoodReal
public import CoreLean.LAA2Ops
public import CoreLean.LP3b

@[expose] public section

/-! # `BgGood` for a gauge field with small plaquettes

The condition `BgGood` of the grid maps with permuted directions at a gauge field `F` whose plaquettes in `Y^{∼-1}` are small
at the scale of the layers, `|F(∂p) - 1| ≤ αL^{-2j}` for the plaquettes in `Y^{∼-1} ∩ Ω_j`. A site `z` within `11L^{m_w+n}` of
`Y^{∼-2}` has the scale `s = j(z)`, and the averages of the levels `l ≤ s` at `z` read `F` within `L^{m_w+s}` of `z`; these points
lie in `Y^{∼-1}` (`near_tildeNeg_two`) and in `Ω_{s-1}` (the separation of the domains), so that the plaquettes there are at most
`αL²L^{-2s}`, and `sgoodCOn_of_plaq` applies: `bgGood_layers`. For a field small at one scale on a set which contains the
points within `12L^{m_w+n}` of `W`: `bgGood_scale`. -/

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace GridMaps

open Lattices SeqDom SequenceAverages SequenceIndex WalkLocal SFBounds WalkBridge PartitionUnity MultiscaleAverages
  LatticePaths WalkFamilies

/-- The distance of two sites from the coordinates of their difference. -/
lemma dinf_le_of_vma {M : ℕ} [NeZero M] {x y : Site M} {K : ℕ} (h : ∀ i, |(x i - y i).valMinAbs| ≤ (K : ℤ)) :
    Blocks.dinf x y ≤ K := by
  refine Finset.sup_le fun i _ => ?_
  have := h i
  rw [Int.abs_eq_natAbs] at this
  exact_mod_cast this

/-- The coordinates of `ofs z v - z` are at most those of `v`. -/
lemma vma_ofs_sub_le {M : ℕ} [NeZero M] (z : Site M) (v : Fin 4 → ℤ) (i : Fin 4) :
    |(ofs z v i - z i).valMinAbs| ≤ |v i| := by
  have e : ofs z v i - z i = ((v i : ℤ) : ZMod M) := by simp [ofs]
  rw [e, Int.abs_eq_natAbs, Int.abs_eq_natAbs]
  exact_mod_cast Blocks.cd_intCast_le (v i)

namespace WGrid

variable (G : WGrid) {N : ℕ} [NeZero N]

/-- **`BgGood` near `Y^{∼-2}`** for plaquettes small at the scale of the layers in `Y^{∼-1}` (see the module documentation). -/
theorem bgGood_layers (GG : GaugeGroup N) (hGc : IsClosed GG.mats) (hN : 1 ≤ N) (h : ℕ) (hh : 1 ≤ h) :
    ∃ c : ℝ, 0 < c ∧ ∀ (G : WGrid), hS G.T = h →
      G.S.mM + G.n ≤ G.T.mT + G.T.k →
      ∀ {F : Config N (SequenceAverages.N0 G.T)}, LatticeKappa.IsGField GG F → ∀ {α : ℝ}, 0 ≤ α → (G.T.L : ℝ) ^ 2 * α ≤ c →
      ∀ Y : Set (Tor (ellT G.T.L G.T.mT)),
      (∀ j ≤ G.T.k, ∀ μ ν x, PlaqIn (G.T.ef ⁻¹' RetainedSmallField.tildeNeg G.T (piSide (S := G.T) G.S.mM G.n) 1 Y ∩ G.T.toDomSeq.Ω j) μ ν x →
        hs (((plaq F μ ν x : (Matrix (Fin N) (Fin N) ℂ)ˣ) : Matrix (Fin N) (Fin N) ℂ) - 1) ≤ α * (((G.T.L : ℝ) ^ 2)⁻¹) ^ j) →
      G.BgGood (RetainedSmallField.tildeNeg G.T (piSide (S := G.T) G.S.mM G.n) 2 Y) F := by
  obtain ⟨c, hc, H⟩ := sgoodCOn_of_plaq GG hGc hN h hh
  refine ⟨c, hc, fun G hSh hmn F hF α hα hαc Y hP => Or.inr fun x hx z hz => ?_⟩
  have hL1 : (1 : ℝ) ≤ (G.T.L : ℝ) ^ 2 := one_le_pow₀ (by exact_mod_cast G.T.Lpos)
  have hL0 : (0 : ℝ) < (G.T.L : ℝ) ^ 2 := zero_lt_one.trans_le hL1
  set s := G.T.toDomSeq.sc z with hs_def
  have hsk : s ≤ G.T.k := G.T.toDomSeq.sc_le z
  have hsn : s ≤ G.n := walkSeq_sc_le G.S G.mw G.hmw G.hC z
  set B : Set (Site (SequenceAverages.N0 G.T)) :=
    {y | ∃ v : Fin 4 → ℤ, (∀ i, |v i| ≤ ((G.S.L ^ (G.mw + s) : ℕ) : ℤ)) ∧ y = ofs z v} with hB
  -- the points which the averages read
  have hBsub : B ⊆ G.T.ef ⁻¹' RetainedSmallField.tildeNeg G.T (piSide (S := G.T) G.S.mM G.n) 1 Y ∩ G.T.toDomSeq.Ω (s - 1) := by
    rintro y ⟨v, hv, rfl⟩
    have hd1 : Blocks.dinf (ofs z v) z ≤ G.S.L ^ (G.mw + s) :=
      dinf_le_of_vma fun i => (vma_ofs_sub_le z v i).trans (hv i)
    have hd2 : Blocks.dinf z x ≤ 11 * G.S.L ^ (G.mw + G.n) := dinf_le_of_vma fun i => by exact_mod_cast hz i
    constructor
    · refine RetainedSmallField.near_tildeNeg_two G.T (piSide_pos G.S.mM G.n)
        (show 0 < 2 * (G.T).L ^ ((G.T).mT + (G.T).k - (G.S.mM + G.n)) by have := (G.T).Lpos; positivity)
        (by exact_mod_cast ellT_eq_piSide G.T hmn) hx ?_
      have h1 : dist (G.T.ef (ofs z v)) (G.T.ef x) ≤ dist (G.T.ef (ofs z v)) (G.T.ef z) + dist (G.T.ef z) (G.T.ef x) :=
        dist_triangle _ _ _
      rw [dist_ef_eq, dist_ef_eq, dist_ef_eq] at h1
      rw [dist_ef_eq]
      have ha := (SequenceAverages.a0_pos G.T).le
      have h2 : (Blocks.dinf (ofs z v) z : ℝ) ≤ ((G.S.L ^ (G.mw + G.n) : ℕ) : ℝ) := by
        exact_mod_cast hd1.trans (Nat.pow_le_pow_right G.S.Lpos (by omega))
      have h3 : (Blocks.dinf z x : ℝ) ≤ 11 * ((G.S.L ^ (G.mw + G.n) : ℕ) : ℝ) := by exact_mod_cast hd2
      have h4 : 24 * G.S.L ^ (G.mw + G.n) ≤ G.S.L ^ (G.S.mM + G.n) := by
        have h5 := G.hMw
        have h6 : G.S.L ^ G.mw ≤ G.S.L ^ (G.mw + 1) := Nat.pow_le_pow_right G.S.Lpos (by omega)
        rw [pow_add, pow_add, ← mul_assoc]
        exact Nat.mul_le_mul_right _ (by omega)
      have h5 : 24 * ((G.S.L ^ (G.mw + G.n) : ℕ) : ℝ) ≤ ((G.S.L ^ (G.S.mM + G.n) : ℕ) : ℝ) := by exact_mod_cast h4
      have h6 : piSide (S := G.T) G.S.mM G.n = ((G.S.L ^ (G.S.mM + G.n) : ℕ) : ℝ) * SequenceAverages.a0 G.T := by
        rw [WalkFamilies.piSide_eq]
        push_cast
        rfl
      rw [h6]
      have h7 := mul_le_mul_of_nonneg_right h2 ha
      have h8 := mul_le_mul_of_nonneg_right h3 ha
      have h9 := mul_le_mul_of_nonneg_right h5 ha
      linarith only [h1, h7, h8, h9]
    · rw [G.T.toDomSeq.mem_iff]
      by_contra hcon
      have hfar := G.T.toDomSeq.far (x := ofs z v) (x' := z) (by omega)
      have hR := G.hR
      have hRM : ((G.S.L ^ (G.mw + s) : ℕ) : ℝ) ≤ G.T.toDomSeq.RM * (G.T.toDomSeq.L : ℝ) ^ (s - 1) := by
        have h1 : G.T.toDomSeq.RM = ((G.T.R * G.T.L ^ G.T.mM : ℕ) : ℝ) := by simp [toDomSeq_RM]
        have h2 : G.T.toDomSeq.L = G.T.L := rfl
        rw [h1, h2]
        have h3 : G.S.L ^ (G.mw + s) ≤ G.T.R * G.T.L ^ G.T.mM * G.T.L ^ (s - 1) := by
          have e1 : G.S.L ^ (G.mw + s) = G.T.L * G.T.L ^ G.T.mM * G.T.L ^ (s - 1) := by
            show G.T.L ^ (G.T.mM + s) = _
            rw [← pow_succ', ← pow_add]; congr 1; omega
          rw [e1]
          exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by
            show G.T.L ≤ G.T.R
            have : 12 * G.T.L ≤ G.T.R := hR
            omega))
        exact_mod_cast h3
      have h4 : (Blocks.dinf (ofs z v) z : ℝ) ≤ ((G.S.L ^ (G.mw + s) : ℕ) : ℝ) := by exact_mod_cast hd1
      linarith only [hfar, hRM, h4]
  have key := H G.T hSh (hn_of_mM G.T (show 2 ≤ G.mw by have := G.hmw4; omega)) hsk (X := B) hF (α := (G.T.L : ℝ) ^ 2 * α) (by positivity) hαc (fun μ ν y p1 p2 p3 p4 => by
    refine (hP (s - 1) (by omega) μ ν y ⟨hBsub p1, hBsub p2, hBsub p3, hBsub p4⟩).trans ?_
    rw [mul_comm ((G.T.L : ℝ) ^ 2) α, mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ hα
    rcases Nat.eq_zero_or_pos s with h0 | hpos
    · rw [h0]; simpa using hL1
    · obtain ⟨t, ht⟩ : ∃ t, s = t + 1 := ⟨s - 1, by omega⟩
      rw [ht, Nat.add_sub_cancel, pow_succ' (((G.T.L : ℝ) ^ 2)⁻¹) t, mul_inv_cancel_left₀ hL0.ne']) z (s + 1) le_rfl
  have hread : ∀ l < s + 1, ∀ v : Fin 4 → ℤ,
      (∀ i, |v i| ≤ (radL (SequenceAverages.hS G.T) l (4 * SequenceAverages.hS G.T + 1) : ℤ)) → ofs z v ∈ B :=
    fun l hl v hv => ⟨v, fun i => (hv i).trans (G.radL_read_le hl), rfl⟩
  exact ⟨key.1.sgood le_rfl hread, key.2.sgood le_rfl hread⟩

/-- **`BgGood` for a field small at one scale** `m ≥ n` on a set `X` which contains the sites within `12L^{m_w+n}` of `W`. -/
theorem bgGood_scale (GG : GaugeGroup N) (hGc : IsClosed GG.mats) (hN : 1 ≤ N) (h : ℕ) (hh : 1 ≤ h) :
    ∃ c : ℝ, 0 < c ∧ ∀ (G : WGrid), hS G.T = h →
      ∀ {F : Config N (SequenceAverages.N0 G.T)}, LatticeKappa.IsGField GG F → ∀ {α : ℝ}, 0 ≤ α → α ≤ c →
      ∀ (W : Set (Tor (ellT G.T.L G.T.mT))) (X : Set (Site (SequenceAverages.N0 G.T))) (m : ℕ), G.n ≤ m → m ≤ G.T.k →
      (∀ x, G.T.ef x ∈ W → ∀ y, Blocks.dinf y x ≤ 12 * G.S.L ^ (G.mw + G.n) → y ∈ X) →
      (∀ μ ν x, PlaqIn X μ ν x →
        hs (((plaq F μ ν x : (Matrix (Fin N) (Fin N) ℂ)ˣ) : Matrix (Fin N) (Fin N) ℂ) - 1) ≤ α * (((G.T.L : ℝ) ^ 2)⁻¹) ^ m) →
      G.BgGood W F := by
  obtain ⟨c, hc, H⟩ := sgoodCOn_of_plaq GG hGc hN h hh
  refine ⟨c, hc, fun G hSh F hF α hα hαc W X m hnm hmk hX hP => Or.inr fun x hx z hz => ?_⟩
  have hsn : G.T.toDomSeq.sc z ≤ G.n := walkSeq_sc_le G.S G.mw G.hmw G.hC z
  have key := H G.T hSh (hn_of_mM G.T (show 2 ≤ G.mw by have := G.hmw4; omega)) hmk (X := X) hF hα hαc (fun μ ν y p1 p2 p3 p4 => hP μ ν y ⟨p1, p2, p3, p4⟩) z
    (G.T.toDomSeq.sc z + 1) (by omega)
  have hread : ∀ l < G.T.toDomSeq.sc z + 1, ∀ v : Fin 4 → ℤ,
      (∀ i, |v i| ≤ (radL (SequenceAverages.hS G.T) l (4 * SequenceAverages.hS G.T + 1) : ℤ)) → ofs z v ∈ X :=
    fun l hl v hv => by
      refine hX x hx _ ?_
      have h1 := G.radL_read_le (j := G.n) (l := l) (by omega)
      have h2 : Blocks.dinf (ofs z v) z ≤ G.S.L ^ (G.mw + G.n) :=
        dinf_le_of_vma fun i => (vma_ofs_sub_le z v i).trans ((hv i).trans h1)
      have h3 : Blocks.dinf z x ≤ 11 * G.S.L ^ (G.mw + G.n) := dinf_le_of_vma fun i => by exact_mod_cast hz i
      have h4 := Blocks.dinf_triangle (ofs z v) z x
      omega
  exact ⟨key.1.sgood le_rfl hread, key.2.sgood le_rfl hread⟩

end WGrid
end GridMaps
end CoreLean
