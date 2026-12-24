module

public import CoreLean.RetainedLandauBoxGeometry
public import CoreLean.LocalSeq

@[expose] public section

/-! The separated sequence of domains for the box gauge. -/

namespace CoreLean.RetainedGauge

open Set Lattices WalkLocal SequenceAverages

noncomputable section

/-- Closed enlargement of a set of box points in the auxiliary torus. -/
def boxEnlargement {p : ℝ} (P : Set (Tor p)) (r : ℝ) : Set (Tor p) :=
  {y | ∃ x ∈ P, dist y x ≤ r}

/-- The ambient grid spacing used in the sequence of boxes. -/
def boxGridSpacing (L k m₁ n : ℕ) : ℝ := ((L ^ m₁ : ℕ) : ℝ) * sp L k n

theorem boxGridSpacing_pos {L k m₁ n : ℕ} (hL : 0 < L) : 0 < boxGridSpacing L k m₁ n :=
  mul_pos (by exact_mod_cast pow_pos hL m₁) (sp_pos hL n)

/-- The cell union at each active scale. The full torus is used at scale zero. -/
def boxCoverDomains (L k mT m₁ active : ℕ) (P : Set (Tor (ellT L mT))) (r : ℕ → ℝ)
    (n : ℕ) : Set (Tor (ellT L mT)) :=
  if n = 0 then univ else if n ≤ active then
    cellUnion (boxGridSpacing L k m₁ n) (boxEnlargement P (r n)) else ∅
private theorem boxDomain_pair_distance (L k mT m₁ R active : ℕ) (hL : 0 < L)
    (P : Set (Tor (ellT L mT))) (r : ℕ → ℝ) {n : ℕ} (hn : 1 ≤ n) (hn' : n < active)
    (hGap : r (n + 1) + (R + 2 : ℝ) * boxGridSpacing L k m₁ n ≤ r n)
    {x y : Tor (ellT L mT)} (hx : x ∉ boxCoverDomains L k mT m₁ active P r n)
    (hy : y ∈ boxCoverDomains L k mT m₁ active P r (n + 1)) :
    (R + 1 : ℝ) * boxGridSpacing L k m₁ n ≤ dist x y := by
  have hs : 0 < boxGridSpacing L k m₁ n := boxGridSpacing_pos hL
  simp only [boxCoverDomains, ite_eq_right (by omega : n ≠ 0), ite_eq_left (by omega : n ≤ active)] at hx
  simp only [boxCoverDomains, ite_eq_right (by omega : n + 1 ≠ 0),
    ite_eq_left (by omega : n + 1 ≤ active)] at hy
  obtain ⟨z, hzx, hz⟩ := exists_out_of_not_mem_cellUnion hs hx
  obtain ⟨c, hc, hyc⟩ := cellUnion_subset _ _ hy
  have hzc : r n < dist z c := lt_of_not_ge (fun h => hz ⟨c, hc, h⟩)
  have hD := (dist_triangle z x c).trans (add_le_add (le_refl (dist z x)) (dist_triangle x y c))
  rw [dist_eq_norm z x] at hD
  calc
    _ = (R + 2 : ℝ) * boxGridSpacing L k m₁ n - boxGridSpacing L k m₁ n := by ring
    _ ≤ r n - r (n + 1) - boxGridSpacing L k m₁ n := by linarith only [hGap]
    _ ≤ dist x y := by linarith only [hD, hzx, hyc, hzc]

/-- The separated, cell-aligned sequence obtained by shrinking the enlarged box. -/
def boxCoverSequence (L k mT m₁ R active : ℕ) (hL : 3 ≤ L) (hOdd : Odd L)
    (hmT : 1 ≤ mT) (hm₁ : m₁ ≤ mT) (hR : 1 ≤ R) (hAct : active ≤ k)
    (P : Set (Tor (ellT L mT))) (r : ℕ → ℝ)
    (hGap : ∀ n, 1 ≤ n → n < active →
      r (n + 1) + (R + 2 : ℝ) * boxGridSpacing L k m₁ n ≤ r n) : SeqDom where
  L := L
  L_odd := hOdd
  three_le_L := hL
  k := k
  mT := mT
  one_le_mT := hmT
  mM := m₁
  mM_le := hm₁
  R := R
  one_le_R := hR
  Ω := boxCoverDomains L k mT m₁ active P r
  Ω_zero := by simp [boxCoverDomains]
  Ω_succ n := by
    rcases n with _ | n
    · simp [boxCoverDomains]
    · intro y hy
      by_cases h : n + 1 + 1 ≤ active
      · by_contra hz
        have H := boxDomain_pair_distance L k mT m₁ R active (by omega) P r
          (by omega : 1 ≤ n + 1) (by omega : n + 1 < active) (hGap _ (by omega) (by omega)) hz hy
        have hs : 0 < boxGridSpacing L k m₁ (n + 1) := boxGridSpacing_pos (by omega)
        rw [dist_self] at H
        exact (mul_pos (by positivity : 0 < (R + 1 : ℝ)) hs).not_ge H
      · simp [boxCoverDomains, h] at hy
  Ω_top n hn := by
    simp [boxCoverDomains, show n ≠ 0 by omega, show ¬ n ≤ active by omega]
  cubes n hn _ := by
    by_cases h : n ≤ active
    · refine ⟨{g | g ∈ Lat (ellT L mT) (boxGridSpacing L k m₁ n) ∧
          cell (boxGridSpacing L k m₁ n) g ⊆ boxEnlargement P (r n)}, fun _ hg => hg.1, ?_⟩
      simp only [boxCoverDomains, ite_eq_right (by omega : n ≠ 0), ite_eq_left h, cellUnion,
        boxGridSpacing]
    · refine ⟨∅, empty_subset _, ?_⟩
      simp [boxCoverDomains, show n ≠ 0 by omega, h]
  sep n hn _ hleft hright := by
    have hn' : n < active := by
      by_contra h
      obtain ⟨y, hy⟩ := hright
      simp [boxCoverDomains, show ¬ n + 1 ≤ active by omega] at hy
    obtain ⟨x₀, hx₀⟩ := hleft
    obtain ⟨y₀, hy₀⟩ := hright
    have hInf : (R + 1 : ℝ) * boxGridSpacing L k m₁ n ≤
        setDist (boxCoverDomains L k mT m₁ active P r n)ᶜ
          (boxCoverDomains L k mT m₁ active P r (n + 1)) := by
      refine le_csInf ⟨_, x₀, hx₀, y₀, hy₀, rfl⟩ ?_
      rintro _ ⟨x, hx, y, hy, rfl⟩
      exact boxDomain_pair_distance L k mT m₁ R active (by omega) P r hn hn' (hGap n hn hn') hx hy
    have hExact : ((R * L ^ m₁ : ℕ) : ℝ) * sp L k n = (R : ℝ) * boxGridSpacing L k m₁ n := by
      unfold boxGridSpacing
      push_cast
      ring
    apply lt_of_lt_of_le _ hInf
    rw [hExact]
    apply mul_lt_mul_of_pos_right (by linarith : (R : ℝ) < R + 1)
    exact boxGridSpacing_pos (by omega)

/-- The terminal domain contains the original box if its enlargement contains a
cell's width around it. This also applies to the depth-zero sequence. -/
theorem boxCoverDomains_terminal_contains (L k mT m₁ active : ℕ) (hL : 0 < L)
    (P : Set (Tor (ellT L mT))) (r : ℕ → ℝ)
    (hRoom : boxGridSpacing L k m₁ active ≤ r active) :
    P ⊆ boxCoverDomains L k mT m₁ active P r active := by
  intro x hx
  by_cases h : active = 0
  · simp [boxCoverDomains, h]
  · simp only [boxCoverDomains, ite_eq_right h, ite_eq_left le_rfl]
    exact mem_cellUnion (boxGridSpacing_pos hL) (fun y hy =>
      ⟨x, hx, (Metric.mem_closedBall.1 hy).trans hRoom⟩)

/-- The radii shrink by at least a separation gap and retain one cell of room
at the terminal scale. -/
def boxCoverRadius (L k m₁ R active n : ℕ) : ℝ :=
  (R + 3 : ℝ) * boxGridSpacing L k m₁ active - (R + 2 : ℝ) * boxGridSpacing L k m₁ n

theorem boxCoverRadius_terminal (L k m₁ R active : ℕ) :
    boxCoverRadius L k m₁ R active active = boxGridSpacing L k m₁ active := by
  unfold boxCoverRadius
  ring

theorem boxCoverRadius_gap (L k m₁ R active n : ℕ) (hL : 3 ≤ L) :
    boxCoverRadius L k m₁ R active (n + 1) +
      (R + 2 : ℝ) * boxGridSpacing L k m₁ n ≤ boxCoverRadius L k m₁ R active n := by
  have h : boxGridSpacing L k m₁ (n + 1) = (L : ℝ) * boxGridSpacing L k m₁ n := by
    unfold boxGridSpacing sp
    rw [pow_succ]
    ring
  have hStep : 2 * boxGridSpacing L k m₁ n ≤ boxGridSpacing L k m₁ (n + 1) := by
    rw [h]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast (show 2 ≤ L by omega))
      (boxGridSpacing_pos (by omega)).le
  have H := mul_le_mul_of_nonneg_left hStep (by positivity : 0 ≤ (R + 2 : ℝ))
  unfold boxCoverRadius
  linarith only [H]

/-- The number of omitted upper scales is uniform. The surviving sequence fits
inside half of the enlargement specified in the box theorem. -/
theorem exists_boxCover_cutoff (L R R₁ : ℕ) (hL : 3 ≤ L) (hR₁ : 1 ≤ R₁) :
    ∃ p : ℕ, ∀ k m₁ j : ℕ,
      let active := j - p
      sp L k j ≤ (L : ℝ) ^ p * sp L k active ∧
      (1 ≤ active → ∀ n, boxCoverRadius L k m₁ R active n ≤
        (R₁ : ℝ) * boxGridSpacing L k m₁ j / 2) := by
  let p := 2 * (R + 3)
  have hp : p < L ^ p := Nat.lt_pow_self (by omega : 1 < L)
  have hLpos : 0 < L := by omega
  have hL' : (1 : ℝ) ≤ L := by exact_mod_cast (show 1 ≤ L by omega)
  refine ⟨p, ?_⟩
  intro k m₁ j active
  have hMul : sp L k (p + active) = (L : ℝ) ^ p * sp L k active := by
    unfold sp
    rw [pow_add]
    ring
  refine ⟨?_, ?_⟩
  · rw [← hMul]
    unfold sp
    exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hL' (by dsimp [active]; omega))
      (eta_pos hLpos).le
  · intro hActive n
    have hj : p + active = j := by dsimp [active] at hActive ⊢; omega
    have hGrid : boxGridSpacing L k m₁ j = (L : ℝ) ^ p * boxGridSpacing L k m₁ active := by
      unfold boxGridSpacing
      rw [← hj, hMul]
      ring
    have hPow : 2 * (R + 3 : ℝ) ≤ (L : ℝ) ^ p := by
      exact_mod_cast (show 2 * (R + 3) ≤ L ^ p from hp.le)
    have hOne : (1 : ℝ) ≤ R₁ := by exact_mod_cast hR₁
    have ha : 0 < boxGridSpacing L k m₁ active := boxGridSpacing_pos hLpos
    have h₁ := mul_le_mul_of_nonneg_right hPow ha.le
    have h₂ : boxGridSpacing L k m₁ j ≤ (R₁ : ℝ) * boxGridSpacing L k m₁ j :=
      le_mul_of_one_le_left (boxGridSpacing_pos hLpos).le hOne
    have h₃ : 0 ≤ (R + 2 : ℝ) * boxGridSpacing L k m₁ n :=
      mul_nonneg (by positivity) (boxGridSpacing_pos hLpos).le
    unfold boxCoverRadius
    rw [← hGrid] at h₁
    linarith only [h₁, h₂, h₃]

end

end CoreLean.RetainedGauge
