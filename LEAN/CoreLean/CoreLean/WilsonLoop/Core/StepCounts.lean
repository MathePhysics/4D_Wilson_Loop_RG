module

public import CoreLean.WilsonLoop.Core.StepNewAction
public import CoreLean.WilsonLoop.Core.LocalDensity
public import CoreLean.WilsonLoop.Core.BoundarySupport
public import CoreLean.WilsonLoop.Core.CollectedConstants
public import CoreLean.WilsonLoop.Core.StepPartsRegular

@[expose] public section

/-!
# The counts of the boundary terms after a step

Core, the proof of `thm:step-density`, "The count": the boundary terms and the relic terms of the new term are countable (`eq:countable`) if those of the old term are. A term of a
scale `i ≤ n` with a site of its support in `Ω_{n+1}` has a linear size of at least `6L^{n+1-i}`, since its domain is near the region `Z_i`, and the point of `Ω_{n+1}` is far from `Z_n`.

* `CubeGrid.sum_cover_mem_le`: the sum over the domains whose cover contains a given cube.
* `isCollectedBound_const`: the number of `eq:collected-bound` for the terms collected at a domain.
* `CoreTerm.boundaryCount_le_of_far`: the count at the last scale.
* `CoreTerm.hasCountableBoundaryTerms_stepNewTerm`: **the new term has countable boundary terms.**
-/

open Finset MeasureTheory
open scoped ENNReal NNReal Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean

namespace WilsonLoop

open Cubes CubeGrid GaugeGroup GaugeGroup.LieSpace

/-- **The domains whose cover contains a given cube** of the coarser grid: one of the `t⁴` cubes in it lies in the domain. -/
theorem CubeGrid.sum_cover_mem_le {n : ℕ} [NeZero n] {g G : CubeGrid n} (h : g.side ∣ G.side) (Δ : G.Idx) {𝓕 : Finset (Finset g.Idx)}
    (h𝓕 : ∀ X ∈ 𝓕, IsConn X ∧ Δ ∈ CubeGrid.cover g G X) :
    ∑ X ∈ 𝓕, Real.exp (-(kappaC * g.linSize X)) ≤ ((G.side / g.side : ℕ) : ℝ) ^ 4 * PolymerGrid.D7 := by
  classical
  calc ∑ X ∈ 𝓕, Real.exp (-(kappaC * g.linSize X))
      ≤ ∑ X ∈ 𝓕, ∑ c ∈ CubeGrid.refine g G {Δ}, if c ∈ X then Real.exp (-(kappaC * g.linSize X)) else 0 := sum_le_sum fun X hX => by
        obtain ⟨c, hcX, hc⟩ := CubeGrid.mem_cover.1 (h𝓕 X hX).2
        have h1 := single_le_sum (f := fun c => if c ∈ X then Real.exp (-(kappaC * g.linSize X)) else 0) (fun c _ => by positivity)
          (CubeGrid.mem_refine.2 (mem_singleton.2 hc))
        rwa [ite_eq_left hcX] at h1
    _ = ∑ c ∈ CubeGrid.refine g G {Δ}, ∑ X ∈ 𝓕 with c ∈ X, Real.exp (-(kappaC * g.linSize X)) := by
        rw [sum_comm]
        exact sum_congr rfl fun c _ => (sum_filter _ _).symm
    _ ≤ ∑ _c ∈ CubeGrid.refine g G {Δ}, PolymerGrid.D7 := sum_le_sum fun c _ => by
        rw [PolymerGrid.D7_eq]
        exact CubeGrid.sum_exp_linSize_le (g := g) le_rfl c _ fun X hX => ⟨(mem_filter.1 hX).2, (h𝓕 X (mem_filter.1 hX).1).1⟩
    _ = _ := by rw [sum_const, nsmul_eq_mul, CubeGrid.card_refine h, card_singleton, one_mul]; push_cast; rfl

/-- **The number of `eq:collected-bound`** bounds the sums of the terms which are collected at a domain. -/
theorem isCollectedBound_const {C : CubeSystem} (hL : 28 ≤ C.L) {ϱ : ℕ → ℝ} {κ : ℝ} (hκ : 2 * (2 ^ 9 * (6 * Real.log 2 + 1)) + 1 ≤ 17 / 20 * κ) {i m : ℕ} {D : ℕ → ℕ}
    (hϱ : 0 ≤ ϱ i) (hD1 : 1 ≤ D i) (hi : i ≤ C.k) (hD : i + D i = m) (hm : m ≤ C.k) {Xh : Finset (C.pi m hm).Idx} (hXh : IsConn Xh) :
    IsCollectedBound C hi hD hm Xh (ϱ i) κ (collectedConst C κ D ϱ i * Real.exp (-(23 / 20 * κ * (C.pi m hm).linSize Xh))) := by
  subst hD
  exact fun s _ hs => CubeSystem.sum_collectedFrom_le (hj := hi) hL hϱ hκ hD1 hm hXh fun X hX => hs X hX

/-- The factor of a scale `m ≥ 1` below the last one. -/
theorem pow_mul_exp_le {L m : ℕ} (hL : 2 ≤ L) : ((L ^ m : ℕ) : ℝ) ^ 4 * Real.exp (-(6 * (L : ℝ) ^ m)) ≤ (1 / 2) ^ m := by
  obtain ⟨x, hx⟩ : ∃ x : ℝ, x = (L : ℝ) ^ m := ⟨_, rfl⟩
  have hm : (m : ℝ) ≤ x := by
    rw [hx]
    exact_mod_cast (Nat.lt_two_pow_self (n := m)).le.trans (Nat.pow_le_pow_left hL m)
  have hx0 : 0 ≤ x := (Nat.cast_nonneg m).trans hm
  have h1 : x ^ 4 ≤ Real.exp (4 * x) := by
    rw [show (4 : ℝ) * x = ((4 : ℕ) : ℝ) * x by norm_num, Real.exp_nat_mul]
    exact pow_le_pow_left₀ hx0 (by linarith only [Real.add_one_le_exp x]) 4
  have h2 : Real.exp (-1) ≤ 1 / 2 := by
    rw [Real.exp_neg, one_div]
    exact inv_anti₀ two_pos (by linarith only [Real.add_one_le_exp (1 : ℝ)])
  push_cast
  rw [← hx]
  calc x ^ 4 * Real.exp (-(6 * x)) ≤ Real.exp (4 * x) * Real.exp (-(6 * x)) := mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le
    _ = Real.exp (-(2 * x)) := by rw [← Real.exp_add]; congr 1; ring
    _ ≤ Real.exp ((m : ℝ) * (-1)) := Real.exp_le_exp.2 (by linarith only [hm, hx0])
    _ = Real.exp (-1) ^ m := Real.exp_nat_mul _ _
    _ ≤ (1 / 2) ^ m := pow_le_pow_left₀ (Real.exp_pos _).le h2 m

/-- A point of `Z_j^∼` has a distance of at most `2MR_ja_j` from `Z_j`. -/
theorem Label.exists_dinf_le_of_mem_enlargedZ {C : CubeSystem} {n : ℕ} (ℓ : Label C n) {j : ℕ} {hj : j ≤ C.k} {x : Site C.size} (hx : x ∈ ℓ.enlargedZ j hj) :
    ∃ z ∈ ℓ.Z j, Blocks.dinf x z ≤ 2 * (C.M * C.R j * C.L ^ j) := by
  obtain ⟨c, hc, hcx⟩ := mem_enlargeIter.1 (CubeGrid.mem_unionSites.1 hx)
  have h1 : ¬ (C.r j hj).sites c ⊆ ℓ.Λ j := fun h => mem_compl.1 hc (CubeGrid.mem_inner.2 h)
  obtain ⟨z, hz, hzΛ⟩ := not_subset.1 h1
  refine ⟨z, mem_compl.2 hzΛ, ?_⟩
  have h2 : (C.r j hj).cubeOf z = c := CubeGrid.mem_sites.1 hz
  rw [← h2] at hcx
  have h3 := CubeGrid.dinf_le_of_near hcx.symm
  rwa [C.r_side] at h3

namespace CoreTerm

variable {N : ℕ} {C : CubeSystem} {G : GaugeGroup N}

open Classical in
/-- **The count at the last scale**: if the domains of the lower scales `j + 1 ≤ n` which are counted there have the linear size `6L^{n-j}`, the count is at most `2c_dom`. -/
theorem boundaryCount_le_of_far {n : ℕ} (t : CoreTerm C G (n + 1)) (hn : n + 1 ≤ C.k) (Δ : (C.pi (n + 1) hn).Idx)
    (hfar : ∀ (j : Fin n) (X : Finset (C.pi (((j.castSucc : Fin (n + 1)) : ℕ) + 1) (t.label.succ_le_k j.castSucc)).Idx), IsConn X →
      t.CountsBoundary (n + 1) hn Δ j.castSucc X ∨ t.CountsRelic (n + 1) hn Δ j.castSucc X → 6 * (C.L : ℝ) ^ (n - j) ≤ (C.pi _ (t.label.succ_le_k j.castSucc)).linSize X) :
    t.boundaryCount (n + 1) hn Δ ≤ 2 * PolymerGrid.D7 := by
  have hD7 := PolymerGrid.D7_pos
  have hcov : ∀ (j : Fin (n + 1)) (X : Finset (C.pi ((j : ℕ) + 1) (t.label.succ_le_k j)).Idx), t.CountsBoundary (n + 1) hn Δ j X ∨ t.CountsRelic (n + 1) hn Δ j X →
      Δ ∈ CubeGrid.cover (C.pi ((j : ℕ) + 1) (t.label.succ_le_k j)) (C.pi (n + 1) hn) X := fun j X h => by
    rcases h with h | ⟨r, hr, -, -, -, -, h⟩
    · exact h.2.2.2
    · exact h
  have hone : ∀ j : Fin (n + 1), ∑ X ∈ (Cubes.domains (C.pi ((j : ℕ) + 1) (t.label.succ_le_k j)).num).filter
      (fun X ↦ (j : ℕ) + 1 ≤ n + 1 ∧ (t.CountsBoundary (n + 1) hn Δ j X ∨ t.CountsRelic (n + 1) hn Δ j X)),
        Real.exp (-(kappaC * (C.pi ((j : ℕ) + 1) (t.label.succ_le_k j)).linSize X)) ≤ ((C.L ^ (n - j) : ℕ) : ℝ) ^ 4 * PolymerGrid.D7 := fun j => by
    have h1 := CubeGrid.sum_cover_mem_le (C.pi_side_dvd_pi_of_le (j := (j : ℕ) + 1) (by have := j.isLt; omega) hn) Δ (𝓕 := (Cubes.domains (C.pi ((j : ℕ) + 1)
      (t.label.succ_le_k j)).num).filter (fun X ↦ (j : ℕ) + 1 ≤ n + 1 ∧ (t.CountsBoundary (n + 1) hn Δ j X ∨ t.CountsRelic (n + 1) hn Δ j X)))
        fun X hX => ⟨mem_domains.1 (mem_filter.1 hX).1, hcov j X (mem_filter.1 hX).2.2⟩
    rwa [C.pi_side_div (by have := j.isLt; omega) _ hn, Nat.add_sub_add_right] at h1
  -- one lower scale
  have hlow : ∀ j : Fin n, ∑ X ∈ (Cubes.domains (C.pi (((j.castSucc : Fin (n + 1)) : ℕ) + 1) (t.label.succ_le_k j.castSucc)).num).filter
      (fun X ↦ ((j.castSucc : Fin (n + 1)) : ℕ) + 1 ≤ n + 1 ∧ (t.CountsBoundary (n + 1) hn Δ j.castSucc X ∨ t.CountsRelic (n + 1) hn Δ j.castSucc X)),
        Real.exp (-(kappaC + 1) * (C.pi (((j.castSucc : Fin (n + 1)) : ℕ) + 1) (t.label.succ_le_k j.castSucc)).linSize X) ≤ (1 / 2) ^ (n - (j : ℕ)) * PolymerGrid.D7 := fun j => by
    have h1 := mul_le_mul_of_nonneg_left (hone j.castSucc) (Real.exp_pos (-(6 * (C.L : ℝ) ^ (n - (j : ℕ))))).le
    have h2 := mul_le_mul_of_nonneg_right (pow_mul_exp_le (L := C.L) (m := n - (j : ℕ)) (by have := C.three_le_L; omega)) hD7.le
    refine le_trans ?_ (h1.trans (le_trans (le_of_eq ?_) h2))
    · rw [mul_sum]
      refine sum_le_sum fun X hX => ?_
      have h3 := hfar j X (mem_domains.1 (mem_filter.1 hX).1) (mem_filter.1 hX).2.2
      rw [← Real.exp_add]
      exact Real.exp_le_exp.2 (by linarith only [h3])
    · rw [Fin.val_castSucc]; ring
  -- the last scale
  have hlast : ∑ X ∈ (Cubes.domains (C.pi (((Fin.last n : Fin (n + 1)) : ℕ) + 1) (t.label.succ_le_k (Fin.last n))).num).filter
      (fun X ↦ ((Fin.last n : Fin (n + 1)) : ℕ) + 1 ≤ n + 1 ∧ (t.CountsBoundary (n + 1) hn Δ (Fin.last n) X ∨ t.CountsRelic (n + 1) hn Δ (Fin.last n) X)),
        Real.exp (-(kappaC + 1) * (C.pi (((Fin.last n : Fin (n + 1)) : ℕ) + 1) (t.label.succ_le_k (Fin.last n))).linSize X) ≤ PolymerGrid.D7 := by
    have h0 : ((C.L ^ (n - ((Fin.last n : Fin (n + 1)) : ℕ)) : ℕ) : ℝ) ^ 4 * PolymerGrid.D7 = PolymerGrid.D7 := by simp
    have h1 := (hone (Fin.last n)).trans_eq h0
    refine (sum_le_sum fun X _ => Real.exp_le_exp.2 ?_).trans h1
    have h2 := (C.pi (((Fin.last n : Fin (n + 1)) : ℕ) + 1) (t.label.succ_le_k (Fin.last n))).linSize_nonneg X
    linarith only [h2]
  have hgeo : ∑ j : Fin n, (1 / 2 : ℝ) ^ (n - (j : ℕ)) ≤ 1 := by
    have h1 : ∑ j : Fin n, (1 / 2 : ℝ) ^ (n - (j : ℕ)) = 1 - (1 / 2) ^ n := by
      rw [Fin.sum_univ_eq_sum_range (fun j => (1 / 2 : ℝ) ^ (n - j)) n]
      clear hlast hlow hone hcov hfar Δ hn t
      induction n with
      | zero => simp
      | succ n ih =>
        rw [sum_range_succ', sum_congr rfl fun j _ => by rw [Nat.add_sub_add_right], ih, Nat.sub_zero, pow_succ]
        ring
    rw [h1]
    linarith only [pow_pos (one_half_pos (α := ℝ)) n]
  rw [boundaryCount, Fin.sum_univ_castSucc]
  have h1 := sum_le_sum fun j (_ : j ∈ (univ : Finset (Fin n))) => hlow j
  rw [← sum_mul] at h1
  have h2 := mul_le_mul_of_nonneg_right hgeo hD7.le
  linarith only [h1, h2, hlast]

open DensityTerm.ComponentForm HistoryTests

variable [CompactSpace G.carrier] [NeZero N] {n : ℕ} {t : CoreTerm C G n} {c : DensityConstants C G} {D : DensityCouplings N C} {f : t.ComponentForm} {r : ℝ} {L : ℕ}
  {O : OldTestsConstants} {K : MinimiserConstants G r L} {hr : G.IsLogRadius r} {hG : G.LieInput} {eMc : ℕ} {hk : n < C.k}
  {T : c.historyTests.StepIdentitySetting O K hr hG eMc t.label hk} {Ω : t.label.newRegions hk} {R : Finset (C.s (n + 1) hk).Idx} {Λ : Finset (C.r (n + 1) hk).Idx}
  (hΛ : (Label.StepChoice.ofCascade (ℓ := t.label) Ω R Λ).newΛ = Λ) {w : StepWeights (f := f) T (Ω := Ω) (R := R) (Λ := Λ)}
  {I : t.stepTermField c f T Ω R Λ → ℂ} {hI : Measurable I} {S : Set (t.stepTermField c f T Ω R Λ)} {hS : MeasurableSet S}
  (ρ : CollectionRadii) (φ : Site C.size → ℝ) (Rn : (hj : n + 1 ≤ C.k) → RTermFamily N (C.pi (n + 1) hj))
  (B : (hj : n + 1 ≤ C.k) → BoundaryFamily N (C.pi (n + 1) hj) (n + 1) t.Pending) (e : ℝ)

/-- A set with no site in `Ω_{n+1}` has the same largest layer for the old and for the new label. -/
theorem topLayer_stepLabel {A : Finset (Site C.size)} (h : Disjoint A ((stepLabel T Ω R Λ).Ω (n + 1))) : (stepLabel T Ω R Λ).topLayer A = t.label.topLayer A := by
  unfold Label.topLayer
  rw [range_add_one (n := n + 1), filter_insert, ite_eq_right (not_not.2 h)]
  refine congrArg (fun s : Finset ℕ => s.sup id) (filter_congr fun i hi => ?_)
  rw [Label.step_Ω_of_ne _ _ (by have := mem_range.1 hi; omega)]

/-- The domains of the boundary terms of the scales `j ≤ n` are the same for the two labels. -/
theorem boundaryDomains_stepLabel (j : Fin n) : (stepLabel T Ω R Λ).boundaryDomains j.castSucc = t.label.boundaryDomains j := by
  have h1 : (j : ℕ) + 1 ≠ n + 1 := by have := j.isLt; omega
  have h2 : (stepLabel T Ω R Λ).enlargedZ (j + 1) (t.label.succ_le_k j) = t.label.enlargedZ (j + 1) (t.label.succ_le_k j) :=
    congrArg (fun s => (C.r (j + 1) (t.label.succ_le_k j)).unionSites (enlargeIter 1 ((C.r (j + 1) (t.label.succ_le_k j)).inner s)ᶜ)) (Label.step_Λ_of_ne _ _ h1)
  refine filter_congr fun X _ => ?_
  exact and_congr (not_congr (iff_of_eq (congrArg (Disjoint _) (Label.step_Ω_of_ne _ _ h1)))) (not_congr (iff_of_eq (congrArg (Disjoint _) h2)))

/-- **The new term has countable boundary terms** (Core, the proof of `thm:step-density`, "The count"), if the old one has. -/
theorem hasCountableBoundaryTerms_stepNewTerm {Sp : DensitySpaces N C} (ht : t.IsDensityTerm c D Sp) (hR : ∀ i ≤ n + 1, 11 ≤ C.R i) (hc : t.HasCountableBoundaryTerms) :
    (stepNewTerm hΛ w I hI (t.action.extend (stepLabel T Ω R Λ) ρ φ Rn B e) S hS).HasCountableBoundaryTerms := by
  classical
  obtain ⟨𝒜, h𝒜⟩ : ∃ 𝒜, 𝒜 = t.action.extend (stepLabel T Ω R Λ) ρ φ Rn B e := ⟨_, rfl⟩
  -- the families of the scales `j ≤ n`
  have hB : ∀ j : Fin n, 𝒜.B (j + 1) (t.label.succ_le_k j) = t.bFamily j := fun j => by
    rw [h𝒜]; exact TermAction.extend_B_of_ne _ _ _ _ _ _ _ (by have := j.isLt; omega) _
  have hrel : 𝒜.relic = t.action.relic := by rw [h𝒜]; rfl
  rw [← h𝒜]
  -- the terms which are counted for the new label
  have hbd : ∀ (j : Fin n) (i : ℕ) (hi : i ≤ C.k) (Δ : (C.pi i hi).Idx) (X : Finset (C.pi ((j : ℕ) + 1) (t.label.succ_le_k j)).Idx),
      (stepNewTerm hΛ w I hI 𝒜 S hS).CountsBoundary i hi Δ j.castSucc X → X ∈ t.label.boundaryDomains j ∧ ¬ (t.bFamily j).VanishesAt X ∧
        (stepLabel T Ω R Λ).layerIndex ((t.bFamily j).support X) (j + 1) = i ∧ Δ ∈ CubeGrid.cover (C.pi ((j : ℕ) + 1) (t.label.succ_le_k j)) (C.pi i hi) X := by
    rintro j i hi Δ X ⟨h1, h2, h3, h4⟩
    have h1' : X ∈ (stepLabel T Ω R Λ).boundaryDomains j.castSucc := h1
    have h2' : ¬ (𝒜.B (j + 1) (t.label.succ_le_k j)).VanishesAt X := h2
    have h3' : (stepLabel T Ω R Λ).layerIndex ((𝒜.B (j + 1) (t.label.succ_le_k j)).support X) (j + 1) = i := h3
    rw [boundaryDomains_stepLabel] at h1'
    rw [hB] at h2' h3'
    exact ⟨h1', h2', h3', h4⟩
  have hrl : ∀ (j : Fin n) (i : ℕ) (hi : i ≤ C.k) (Δ : (C.pi i hi).Idx) (X : Finset (C.pi ((j : ℕ) + 1) (t.label.succ_le_k j)).Idx),
      (stepNewTerm hΛ w I hI 𝒜 S hS).CountsRelic i hi Δ j.castSucc X → ∃ r, ∃ hr : r ∈ t.label.relics, r.1 = (j : ℕ) + 1 ∧
        (C.pi r.1 (t.label.relic_scale_le_k hr)).sites (t.relicTerm r hr).cube = (C.pi ((j : ℕ) + 1) (t.label.succ_le_k j)).unionSites X ∧
          ¬ (t.relicTerm r hr).term.VanishesAt {(t.relicTerm r hr).cube} ∧
          (stepLabel T Ω R Λ).layerIndex ((t.relicTerm r hr).term.support {(t.relicTerm r hr).cube}) r.1 = i ∧
            Δ ∈ CubeGrid.cover (C.pi ((j : ℕ) + 1) (t.label.succ_le_k j)) (C.pi i hi) X := by
    rintro j i hi Δ X ⟨r, hr, h1, h2, h3, h4, h5⟩
    have hr' : r ∈ t.label.relics := hr
    have h2' : (C.pi r.1 (t.label.relic_scale_le_k hr')).sites (𝒜.relic r (t.label.relic_scale_le_k hr')).cube = (C.pi ((j : ℕ) + 1) (t.label.succ_le_k j)).unionSites X := h2
    have h3' : ¬ (𝒜.relic r (t.label.relic_scale_le_k hr')).term.VanishesAt {(𝒜.relic r (t.label.relic_scale_le_k hr')).cube} := h3
    have h4' : (stepLabel T Ω R Λ).layerIndex ((𝒜.relic r (t.label.relic_scale_le_k hr')).term.support {(𝒜.relic r (t.label.relic_scale_le_k hr')).cube}) r.1 = i := h4
    rw [hrel] at h2' h3' h4'
    exact ⟨r, hr', h1, h2', h3', h4', h5⟩
  -- the layer of a set for the two labels
  have hlay : ∀ (A : Finset (Site C.size)) (j i : ℕ), i ≤ n → (stepLabel T Ω R Λ).layerIndex A j = i → t.label.layerIndex A j = i := fun A j i hi h => by
    have h1 : Disjoint A ((stepLabel T Ω R Λ).Ω (n + 1)) := by
      by_contra h1
      have h2 := (stepLabel T Ω R Λ).le_topLayer le_rfl h1
      have h3 := (le_max_left _ _).trans h.le
      omega
    rw [← h, Label.layerIndex, Label.layerIndex, topLayer_stepLabel h1]
  intro i hi Δ
  rcases Nat.lt_or_ge n i with hin | hin
  · obtain rfl : i = n + 1 := by omega
    -- the terms with a site of the support in `Ω_{n+1}` are far
    have key : ∀ (m : ℕ) (hm : m ≤ n) (hmk : m ≤ C.k) (X : Finset (C.pi m hmk).Idx) (w' k' : ℕ), IsConn X → w' = 0 ∨ w' = 3 → k' ≤ C.R m / 8 + 4 →
        (∃ y ∈ (C.pi m hmk).unionSites X, ∃ z ∈ t.label.Z m, Blocks.dinf y z ≤ 2 * (C.M * C.R m * C.L ^ m)) →
          (stepLabel T Ω R Λ).layerIndex (t.label.boundarySupport m hmk w' k' X) m = n + 1 → 6 * (C.L : ℝ) ^ (n + 1 - m) ≤ (C.pi m hmk).linSize X := by
      rintro m hm hmk X w' k' hX hw' hk' ⟨y, hy, z, hz, hyz⟩ hl
      have h1 : ¬ Disjoint (t.label.boundarySupport m hmk w' k' X) ((stepLabel T Ω R Λ).Ω (n + 1)) := fun h1 => by
        rw [Label.layerIndex, topLayer_stepLabel h1] at hl
        have h2 := max_le (t.label.topLayer_le (t.label.boundarySupport m hmk w' k' X)) hm
        omega
      obtain ⟨x, hx, hxΩ⟩ := not_disjoint_iff.1 h1
      refine t.label.linSize_far hm hk hX (by omega) hk' (hR m (by omega)) (hR _ le_rfl) hy hz hyz hx fun z' hz' => ?_
      rw [Label.step_Ω_succ] at hxΩ
      have h2 := t.label.distGE_Z_of_mem_newRegions Ω.2 x hxΩ z' hz'
      have h3 : 0 < C.M * C.R (n + 1) * C.L ^ (n + 1) := Nat.mul_pos (Nat.mul_pos (pow_pos C.L_pos _) (pow_pos C.L_pos _)) (pow_pos C.L_pos _)
      have h4 : 8 * C.M * C.R (n + 1) * C.L ^ (n + 1) = 8 * (C.M * C.R (n + 1) * C.L ^ (n + 1)) := by ring
      omega
    refine boundaryCount_le_of_far _ hk Δ fun j X hX h => ?_
    have hj : (j : ℕ) + 1 ≤ n := j.isLt
    have e1 : n - (j : ℕ) = n + 1 - ((j : ℕ) + 1) := by omega
    rw [e1]
    rcases h with h | h
    · obtain ⟨h1, -, h3, -⟩ := hbd j _ _ _ _ h
      obtain ⟨ρ', hb, -⟩ := ht.boundary j
      rw [hb.support_eq X h1] at h3
      obtain ⟨-, -, h4⟩ := mem_filter.1 h1
      obtain ⟨y, hy, hyZ⟩ := not_disjoint_iff.1 h4
      obtain ⟨z, hz, hyz⟩ := t.label.exists_dinf_le_of_mem_enlargedZ hyZ
      exact key _ hj _ X _ _ hX hb.width_eq hb.range_le ⟨y, hy, z, hz, hyz⟩ h3
    · obtain ⟨⟨m, Y⟩, hr, h1, h2, -, h4, -⟩ := hrl j _ _ _ _ h
      obtain rfl : m = (j : ℕ) + 1 := h1
      obtain ⟨ρ', hb, -⟩ := ht.relic _ hr
      have hcube := ht.relic_cube _ hr
      have hXc : X = {(t.relicTerm _ hr).cube} := CubeGrid.unionSites_injective (h2.symm.trans (CubeGrid.unionSites_singleton _).symm)
      rw [hb.support_eq _ (Set.mem_singleton _), ← hXc] at h4
      have hy : (C.pi ((j : ℕ) + 1) (t.label.relic_scale_le_k hr)).centre (t.relicTerm _ hr).cube ∈ (C.pi ((j : ℕ) + 1) (t.label.relic_scale_le_k hr)).sites (t.relicTerm _ hr).cube :=
        CubeGrid.centre_mem_sites _
      refine key _ hj _ X _ _ hX hb.width_eq hb.range_le ⟨_, h2 ▸ hy, _, mem_compl.2 fun hy' => ?_, (Blocks.dinf_self _).le.trans (Nat.zero_le _)⟩ h4
      exact disjoint_left.1 (t.label.relic_disjoint_Λ _ hr) (CubeGrid.mem_inner.1 hcube.1 hy) hy'
  · refine le_trans ?_ (hc i hin Δ)
    unfold boundaryCount
    rw [Fin.sum_univ_castSucc]
    have h0 : ((Cubes.domains (C.pi (((Fin.last n : Fin (n + 1)) : ℕ) + 1) ((stepNewTerm hΛ w I hI 𝒜 S hS).label.succ_le_k (Fin.last n))).num).filter fun X =>
        ((Fin.last n : Fin (n + 1)) : ℕ) + 1 ≤ i ∧ ((stepNewTerm hΛ w I hI 𝒜 S hS).CountsBoundary i (hi.trans (stepNewTerm hΛ w I hI 𝒜 S hS).label.ord_le) Δ (Fin.last n) X ∨
          (stepNewTerm hΛ w I hI 𝒜 S hS).CountsRelic i (hi.trans (stepNewTerm hΛ w I hI 𝒜 S hS).label.ord_le) Δ (Fin.last n) X)) = ∅ :=
      filter_eq_empty_iff.2 fun X _ h => by have h1 := h.1; rw [Fin.val_last] at h1; omega
    rw [h0, sum_empty, add_zero]
    refine sum_le_sum fun j _ => sum_le_sum_of_subset_of_nonneg (fun X hX => ?_) fun _ _ _ => (Real.exp_pos _).le
    obtain ⟨h1, h2, h3⟩ := mem_filter.1 hX
    refine mem_filter.2 ⟨h1, h2, h3.imp (fun h => ?_) fun h => ?_⟩
    · obtain ⟨k1, k2, k3, k4⟩ := hbd j _ _ _ _ h
      exact ⟨k1, k2, hlay _ _ _ hin k3, k4⟩
    · obtain ⟨r, hr, k1, k2, k3, k4, k5⟩ := hrl j _ _ _ _ h
      exact ⟨r, hr, k1, k2, k3, hlay _ _ _ hin k4, k5⟩

end CoreTerm

end WilsonLoop

end CoreLean

end
