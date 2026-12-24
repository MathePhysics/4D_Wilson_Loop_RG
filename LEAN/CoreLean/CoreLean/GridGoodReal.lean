module

public import CoreLean.UnitFormCov
public import CoreLean.RealWalkFamiliesI
public import CoreLean.GridFam
public import CoreLean.GridU4
public import CoreLean.GridCellBase

@[expose] public section

/-! # The averages of a real pair are good

A gauge field `U` with values in `G` whose plaquettes in a set `Q` are small at the scale `n`, `|U(∂p) - 1| ≤ αL^{-2n}`, has good
averages of the level `n` at the sites `y` of `T^{(n)}` for which the blocks of the points within `3h + 1` of `y` lie in `Q`
(`good_of_plaq`): the plaquettes of `Mⁿ(U)` are at most `20L²α` there (`ulf_plaq`), and `core_good` applies. With it the condition
`SGoodCOn` of the grid maps with permuted directions holds for such a field at every site (`sgoodCOn_of_plaq`). -/

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace GridMaps

open Lattices SeqDom SequenceAverages SequenceIndex WalkLocal SFBounds WalkBridge PartitionUnity MultiscaleAverages RetainedUnit
  RetainedGauge LatticePaths RegularAverages RelativeAverage RetainedSmallField WalkFamilies
  AxialStraightLattice

variable {N : ℕ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

/-- **Small plaquettes give good averages** (see the module documentation). -/
theorem good_of_plaq [NeZero N] (G : GaugeGroup N) (hGc : IsClosed G.mats) (hN : 1 ≤ N) (h : ℕ) (hh : 1 ≤ h) :
    ∃ c : ℝ, 0 < c ∧ ∀ (S : SeqDom), hS S = h → (∀ l, 4 * hS S + 4 ≤ nn (hS S) S.mT S.k l) →
      ∀ {n : ℕ}, n ≤ S.k → ∀ {Q : Set (Site (SequenceAverages.N0 S))} {U : Config N (SequenceAverages.N0 S)},
      LatticeKappa.IsGField G U → ∀ {α : ℝ}, 0 ≤ α → α ≤ c →
      (∀ μ ν x, x ∈ Q → x + unit _ μ ∈ Q → x + unit _ ν ∈ Q → x + unit _ μ + unit _ ν ∈ Q →
        hs (((plaq U μ ν x : GLN) : Mat) - 1) ≤ α * (((S.L : ℝ) ^ 2)⁻¹) ^ n) →
      ∀ y : Site (nn (hS S) S.mT S.k n), (⋃ z ∈ RetainedUnit.DeltaP y (hS S), blockN S n z) ⊆ Q →
        GoodAt (Vq (hS S) S.mT S.k U n) y (hS S) ∧ ∀ κ, LoopsGood (Vq (hS S) S.mT S.k U n) y κ (hS S) := by
  obtain ⟨c₁, C, hc₁, hC, hDec⟩ := ulf_decomp G hGc hN h hh
  obtain ⟨cp, hcp, hPl⟩ := ulf_plaq G hGc hN h hh
  choose cg hcg hcore using fun μ => RelativeAverage.core_good (N := N) h μ
  obtain ⟨c₀, hc₀, hc₀μ⟩ : ∃ c₀ : ℝ, 0 < c₀ ∧ ∀ μ, c₀ ≤ cg μ :=
    ⟨min (min (cg 0) (cg 1)) (min (cg 2) (cg 3)), lt_min (lt_min (hcg 0) (hcg 1)) (lt_min (hcg 2) (hcg 3)), fun μ => by
      fin_cases μ
      · exact (min_le_left _ _).trans (min_le_left _ _)
      · exact (min_le_left _ _).trans (min_le_right _ _)
      · exact (min_le_right _ _).trans (min_le_left _ _)
      · exact (min_le_right _ _).trans (min_le_right _ _)⟩
  refine ⟨min (c₁ / 2) (min (cp / 2) (c₀ / 2)), lt_min (by positivity) (lt_min (by positivity) (by positivity)), ?_⟩
  intro S hSh hlev n hn Q U hU α hα hαc hP y hbox
  subst hSh
  have a1 : α ≤ c₁ / 2 := hαc.trans (min_le_left _ _)
  have a2 : α ≤ cp / 2 := hαc.trans ((min_le_right _ _).trans (min_le_left _ _))
  have a3 : α ≤ c₀ / 2 := hαc.trans ((min_le_right _ _).trans (min_le_right _ _))
  have hα' : 0 ≤ α / 10 := by positivity
  have h1 : α / 10 + 0 < c₁ := by linarith only [a1, hα, hc₁]
  have h2 : α / 10 + 0 < cp := by linarith only [a2, hα, hcp]
  have hPW : PlaqWith G S n Q U 0 (α / 10) 0 := by
    refine ⟨fun μ ν x p1 p2 p3 p4 => ?_, fun μ x => G.lie_subset_lieC G.zero_mem_lie, fun μ x _ _ => ?_, fun μ μ' ν x _ _ _ _ _ => ?_⟩
    · have := hP μ ν x p1 p2 p3 p4
      rwa [show 10 * (α / 10) = α by ring]
    · simp
    · simp [Ad]
  have hblk : ∀ z ∈ RetainedUnit.DeltaP y (hS S), blockN S n z ⊆ Q := fun z hz w hw => hbox (Set.mem_biUnion hz hw)
  have hG : ∀ ν z, blockN S n z ⊆ Q → blockN S n (z + unit _ ν) ⊆ Q → Vq (hS S) S.mT S.k U n ν z ∈ G.carrier :=
    fun ν z p1 p2 => by
      rw [(hDec S rfl n hn Q U hU 0 (α / 10) 0 hα' le_rfl h1 hPW ν z p1 p2).2.2]
      exact SFBounds.VBchain_mem _ _ _ G hGc _ hU n ν z
  have hW : ∀ ν z, blockN S n z ⊆ Q → blockN S n (z + unit _ ν) ⊆ Q →
      gExt G (Vq (hS S) S.mT S.k U n) ν z = Vq (hS S) S.mT S.k U n ν z := fun ν z p1 p2 => gExt_eq (hG ν z p1 p2)
  have key : ∀ μ, GoodAt (gExt G (Vq (hS S) S.mT S.k U n)) y (hS S) ∧
      LoopsGood (gExt G (Vq (hS S) S.mT S.k U n)) y μ (hS S) := fun μ => by
    have hP' : ∀ μ' ν' z, LatticePaths.PlaqIn (boxR y (loD (hS S)) (hiD (hS S) μ μ)) μ' ν' z →
        hs (((plaq (gExt G (Vq (hS S) S.mT S.k U n)) μ' ν' z : GLN) : Mat) - 1) ≤ 20 * (α / 10) := by
      rintro μ' ν' z ⟨m1, m2, m3, m4⟩
      have b0 := hblk _ (boxR_deltaP m1)
      have b1 := hblk _ (boxR_deltaP m2)
      have b2 := hblk _ (boxR_deltaP m3)
      have b3 := hblk _ (boxR_deltaP m4)
      have e3 : z + unit _ ν' + unit _ μ' = z + unit _ μ' + unit _ ν' := add_right_comm _ _ _
      rw [gExt_plaq_eq _ μ' ν' z (hG _ _ b0 b1) (hG _ _ b1 b3) (hG _ _ b2 (by rw [e3]; exact b3)) (hG _ _ b0 b2)]
      exact hPl S rfl n hn Q U hU 0 (α / 10) 0 hα' le_rfl h2 hPW μ' ν' z b0 b1 b2 b3
    have hc := hcore μ (gExt G (Vq (hS S) S.mT S.k U n)) (gExt_isG G _).gauge (hlev n) y (20 * (α / 10)) 0 (by positivity) le_rfl
      (by linarith only [a3, hc₀μ μ, hα]) (hcg μ).le hP' 0 (fun ρ z _ => by simp)
    rw [RelativeAverage.moveC_zero] at hc
    exact ⟨hc.1, hc.2.2.1⟩
  have hroom : 4 * hS S + 2 ≤ nn (hS S) S.mT S.k n := by have := hlev n; omega
  refine ⟨(goodAt_local hroom fun ν z hz hz' => ?_).1 (key 0).1, fun κ => (loopsGood_local hroom fun ν z hz hz' => ?_).1 (key κ).2⟩
  · exact hW ν z (hblk _ (inBc_deltaP (μ := 0) (Or.inl hz))) (hblk _ (inBc_deltaP (μ := 0) (Or.inl hz')))
  · exact hW ν z (hblk _ (inBc_deltaP hz)) (hblk _ (inBc_deltaP hz'))

/-- `LˡR ≤ radL_l R`. -/
lemma le_radL (hh : ℕ) : ∀ l R, (2 * hh + 1) ^ l * R ≤ radL hh l R
  | 0, R => by simp [radL]
  | l + 1, R => by
    show _ ≤ radL hh l ((2 * hh + 1) * R + 5 * hh + (2 * hh + 1) + 1)
    refine le_trans ?_ (le_radL hh l _)
    rw [pow_succ, mul_assoc]
    exact Nat.mul_le_mul_left _ (by omega)

/-- The blocks of the points within `3h + 1` of a site `w` of `T^{(l)}` lie in the box which the averages of the level `l` at `w`
read. -/
lemma blocks_sub_box {S : SeqDom} (hh : 1 ≤ hS S) {l : ℕ} (hl : l ≤ S.k) (w : Site (nn (hS S) S.mT S.k l))
    {X : Set (Site (SequenceAverages.N0 S))}
    (hb : ∀ v : Fin 4 → ℤ, (∀ i, |v i| ≤ (radL (hS S) l (4 * hS S + 1) : ℤ)) → ofs (upN (hS S) S.mT S.k l w) v ∈ X) :
    (⋃ z ∈ RetainedUnit.DeltaP w (hS S), blockN S l z) ⊆ X := by
  intro x hx
  obtain ⟨z, hz, hxz⟩ := Set.mem_iUnion₂.1 hx
  have ha : 0 < SequenceAverages.a0 S := SequenceAverages.a0_pos S
  have hL : 2 * hS S + 1 = S.L := (SequenceAverages.L_eq S).symm
  have h1 : ∀ i, |(x i - upN (hS S) S.mT S.k l z i).valMinAbs| ≤ (((2 * hS S + 1) ^ l : ℕ) : ℤ) := fun i => by
    have h2 : dist (S.ef x) (levelPoint S l z) ≤ sp S.L S.k l / 2 := hxz
    rw [levelPoint_eq_ef S hl, dist_ef_eq] at h2
    have h3 : sp S.L S.k l = (S.L : ℝ) ^ l * SequenceAverages.a0 S := by simp [sp, SequenceAverages.a0]
    rw [h3] at h2
    have h4 : (Blocks.dinf x (upN (hS S) S.mT S.k l z) : ℝ) ≤ (S.L : ℝ) ^ l := by
      refine le_of_mul_le_mul_right ?_ ha
      have h5 : 0 ≤ (S.L : ℝ) ^ l * SequenceAverages.a0 S := by positivity
      linarith only [h2, h5]
    have h6 : Blocks.dinf x (upN (hS S) S.mT S.k l z) ≤ S.L ^ l := by exact_mod_cast h4
    have h7 : Blocks.cd (x i - upN (hS S) S.mT S.k l z i) ≤ S.L ^ l :=
      (Finset.le_sup (f := fun i => Blocks.cd (x i - upN (hS S) S.mT S.k l z i)) (Finset.mem_univ i)).trans h6
    rw [hL, Int.abs_eq_natAbs]
    exact_mod_cast h7
  have h2 : ∀ i, |(z i - w i).valMinAbs| ≤ ((3 * hS S + 1 : ℕ) : ℤ) := fun i => by
    have h3 : Blocks.cd (z i - w i) ≤ 3 * hS S + 1 :=
      (Finset.le_sup (f := fun i => Blocks.cd (z i - w i)) (Finset.mem_univ i)).trans hz
    rw [Int.abs_eq_natAbs]
    exact_mod_cast h3
  rw [ofs_vma (upN (hS S) S.mT S.k l z) x, ofs_vma w z, upN_ofs_Lz (hS S) S.mT S.k l hl, ofs_ofs]
  refine hb _ fun i => ?_
  rw [Pi.add_apply]
  have h3 : (((2 * hS S + 1) ^ l * (4 * hS S + 1) : ℕ) : ℤ) ≤ (radL (hS S) l (4 * hS S + 1) : ℤ) := by
    exact_mod_cast le_radL (hS S) l _
  refine le_trans ?_ h3
  have h0 : (0 : ℤ) ≤ (((2 * hS S + 1) ^ l : ℕ) : ℤ) := Int.natCast_nonneg _
  have h4 : |Lz (hS S) ^ l * (z i - w i).valMinAbs| ≤ (((2 * hS S + 1) ^ l : ℕ) : ℤ) * ((3 * hS S + 1 : ℕ) : ℤ) := by
    have e : Lz (hS S) ^ l = (((2 * hS S + 1) ^ l : ℕ) : ℤ) := by unfold Lz; push_cast; ring
    rw [e, abs_mul, abs_of_nonneg h0]
    exact mul_le_mul_of_nonneg_left (h2 i) h0
  have h5 := h1 i
  rw [ofs_vma w z, upN_ofs_Lz (hS S) S.mT S.k l hl] at h5
  refine (abs_add_le _ _).trans ((add_le_add h4 h5).trans ?_)
  have h6 : (((2 * hS S + 1) ^ l : ℕ) : ℤ) * ((3 * hS S + 1 + 1 : ℕ) : ℤ) ≤
      (((2 * hS S + 1) ^ l : ℕ) : ℤ) * ((4 * hS S + 1 : ℕ) : ℤ) := mul_le_mul_of_nonneg_left (by exact_mod_cast (by omega)) h0
  push_cast at h6 ⊢
  linarith only [h6]

/-- **The averages of a gauge field with small plaquettes on `X` satisfy the condition of the grid maps with permuted directions**
at every site, for the levels up to `n` if the plaquettes are small at the scale `n`. -/
theorem sgoodCOn_of_plaq [NeZero N] (G : GaugeGroup N) (hGc : IsClosed G.mats) (hN : 1 ≤ N) (h : ℕ) (hh : 1 ≤ h) :
    ∃ c : ℝ, 0 < c ∧ ∀ (S : SeqDom), hS S = h → (∀ l, 4 * hS S + 4 ≤ nn (hS S) S.mT S.k l) →
      ∀ {n : ℕ}, n ≤ S.k → ∀ {X : Set (Site (SequenceAverages.N0 S))} {U : Config N (SequenceAverages.N0 S)},
      LatticeKappa.IsGField G U → ∀ {α : ℝ}, 0 ≤ α → α ≤ c →
      (∀ μ ν x, x ∈ X → x + unit _ μ ∈ X → x + unit _ ν ∈ X → x + unit _ μ + unit _ ν ∈ X →
        hs (((plaq U μ ν x : GLN) : Mat) - 1) ≤ α * (((S.L : ℝ) ^ 2)⁻¹) ^ n) →
      ∀ x J, J ≤ n + 1 → SGoodCOn X U x J := by
  obtain ⟨c, hc, H⟩ := good_of_plaq G hGc hN h hh
  refine ⟨c, hc, fun S hSh hlev n hn X U hU α hα hαc hP x J hJ => ?_⟩
  have h1 : SGoodOn X U x J := by
    intro l hl hb w hw
    subst hw
    have hln : l ≤ n := by omega
    refine H S hSh hlev (hln.trans hn) hU hα hαc (fun μ ν x p1 p2 p3 p4 => (hP μ ν x p1 p2 p3 p4).trans ?_) w
      (blocks_sub_box (by rw [hSh]; exact hh) (hln.trans hn) w hb)
    have hL1 : (1 : ℝ) ≤ (S.L : ℝ) ^ 2 := one_le_pow₀ (by exact_mod_cast S.Lpos)
    exact mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one (by positivity) (inv_le_one_of_one_le₀ hL1) hln) hα
  exact ⟨h1, by rw [conjCfg_of_gauge hU]; exact h1⟩

end GridMaps
end CoreLean
