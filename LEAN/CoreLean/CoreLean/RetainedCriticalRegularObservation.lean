module

public import CoreLean.RetainedCriticalRegularStatement
public import CoreLean.CriticalRegularArith
public import CoreLean.RetainedVariationalDataCovariance
public import CoreLean.RetainedLandauGaugeInitialScale

@[expose] public section

/-! The scale and enclosing ball used to improve a single plaquette. -/

namespace CoreLean.RetainedVariational

open Lattices SeqDom SequenceAverages SequenceIndex RetainedGauge LatticePaths Metric
  BlockHolonomies
open scoped Matrix.Norms.L2Operator

noncomputable section

local notation "Torus[" S "]" => Tor (ellT (SeqDom.L S) (SeqDom.mT S))

private theorem critical_regular_add_ball_budget {D L M a : ℝ} (ha : 0 ≤ a)
    (hBudget : L * (D + 2) ≤ M - D - 4 - L) :
    (D + 2) * (L * a) + L * a + (D + 4) * a ≤ M * a := by
  calc
    _ = (L * (D + 2) + L + D + 4) * a := by ring
    _ ≤ M * a := mul_le_mul_of_nonneg_right (by linarith only [hBudget]) ha

private theorem critical_regular_next_ball (S : SeqDom) {D : ℝ}
    (hDist : D + 3 ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ))
    (hBudget : (S.L : ℝ) * (D + 2) ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ) - D - 4 - S.L)
    {m : ℕ} (ht : m + 1 ≤ S.k) {x w z : Torus[S]}
    (hxOut : x ∉ S.Ω (m + 1)) (hw : w ∈ S.Ω (m + 1))
    (hwX : dist w x < (D + 3) * sp S.L S.k m + a0 S)
    (hxZ : dist x z ≤ sp S.L S.k (m + 1) / 2) :
    closedBall z ((D + 2) * sp S.L S.k (m + 1)) ⊆ S.Ω m \ S.Ω (m + 1 + 1) := by
  let M := ((S.R * S.L ^ S.mM : ℕ) : ℝ)
  have ha (j : ℕ) : 0 < sp S.L S.k j := Lattices.sp_pos S.Lpos j
  have ha₀ : a0 S = sp S.L S.k 0 := by simp only [sp, a0, pow_zero, one_mul]
  intro q hq
  have hqZ := Metric.mem_closedBall.mp hq
  have hqX : dist q x < (D + 3) * sp S.L S.k (m + 1) := by
    exact (dist_triangle q z x).trans_lt (by rw [dist_comm z x]; nlinarith only [hqZ, hxZ, ha (m + 1)])
  have hOut : q ∉ S.Ω (m + 1 + 1) := by
    intro hqIn
    have hm₁ : m + 1 < S.k := by
      by_contra! h
      exact Set.notMem_empty _ (S.Ω_top (m + 1 + 1) (by omega) ▸ hqIn)
    have hSep := S.sep (m + 1) (by omega) hm₁ ⟨x, hxOut⟩ ⟨q, hqIn⟩
    have hdist := (setDist_le hxOut hqIn : setDist (S.Ω (m + 1))ᶜ (S.Ω (m + 1 + 1)) ≤ dist x q)
    rw [dist_comm x q] at hdist
    have hM := mul_le_mul_of_nonneg_right hDist (ha (m + 1)).le
    exact (hqX.trans_le hM).not_ge (hSep.le.trans hdist)
  refine ⟨?_, hOut⟩
  by_cases hm₀ : m = 0
  · rw [hm₀, S.Ω_zero]
    exact Set.mem_univ _
  by_contra hqOut
  have hSep := S.sep m (by omega) (by omega) ⟨q, hqOut⟩ ⟨w, hw⟩
  have hSep' := hSep.trans_le (setDist_le hqOut hw : setDist (S.Ω m)ᶜ (S.Ω (m + 1)) ≤ dist q w)
  have h0m : a0 S ≤ sp S.L S.k m := ha₀.le.trans (S.sp_mono (Nat.zero_le _))
  have hWX : dist x w < (D + 4) * sp S.L S.k m := by
    rw [dist_comm]
    exact hwX.trans_le (by nlinarith only [h0m])
  have hzX : dist z x ≤ sp S.L S.k (m + 1) := by
    rw [dist_comm]
    exact hxZ.trans (half_le_self (ha (m + 1)).le)
  have hTri : dist q w ≤ dist q z + dist z x + dist x w :=
    (dist_triangle q x w).trans (add_le_add (dist_triangle q z x) le_rfl)
  have hBounds : dist q z + dist z x + dist x w ≤
      (D + 2) * sp S.L S.k (m + 1) + sp S.L S.k (m + 1) + (D + 4) * sp S.L S.k m :=
    add_le_add (add_le_add hqZ hzX) hWX.le
  have hSize : (D + 2) * sp S.L S.k (m + 1) + sp S.L S.k (m + 1) + (D + 4) * sp S.L S.k m ≤
      M * sp S.L S.k m := by
    rw [SeqDom.sp_succ S.L S.k m]
    exact critical_regular_add_ball_budget (ha m).le hBudget
  exact hSep'.not_ge (hTri.trans (hBounds.trans hSize))

/-- A plaquette which is not a prescribed scale-zero plaquette has an
observation ball at its largest scale or the next scale. -/
theorem retained_critical_regular_observation (S : SeqDom) {D : ℝ} (hD : 0 ≤ D)
    (hRM : ((S.L : ℝ) + 1) * (D + 5) ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ))
    {m : ℕ} (hm : m ≤ S.k) (p : Set Torus[S]) (x : Torus[S])
    (hxp : x ∈ p) (hclose : ∀ q ∈ p, dist q x ≤ a0 S) (hΩ : p ⊆ S.Ω m)
    (hxOut : x ∉ S.Ω (m + 1)) (hZero : m = 0 → ∃ w ∈ p, w ∈ S.Ω 1) :
    ∃ t : ℕ, (t = m ∨ t = m + 1) ∧ 1 ≤ t ∧ t ≤ S.k ∧
    ∃ z ∈ S.TL t, dist x z ≤ sp S.L S.k t / 2 ∧
      p ⊆ closedBall z (sp S.L S.k t) ∧
      closedBall z ((D + 2) * sp S.L S.k t) ⊆ S.Ω (t - 1) \ S.Ω (t + 1) := by
  let M := ((S.R * S.L ^ S.mM : ℕ) : ℝ)
  have hL : (1 : ℝ) ≤ S.L := by exact_mod_cast S.Lpos
  have hL₃ : (3 : ℝ) ≤ S.L := by exact_mod_cast S.three_le_L
  have hLpos : (0 : ℝ) < S.L := zero_lt_one.trans_le hL
  obtain ⟨hDistL, hDist, hBudget⟩ := CriticalRegularArith.ball_distances (R := M) (M₁ := 1) hL hD
    (by simpa only [mul_one] using hRM)
  simp only [mul_one] at hDistL hDist hBudget
  have hML : (D + 3) * S.L ≤ M := (le_div_iff₀ hLpos).1 hDistL
  have ha (j : ℕ) : 0 < sp S.L S.k j := Lattices.sp_pos S.Lpos j
  have ha₀ : a0 S = sp S.L S.k 0 := by simp only [sp, a0, pow_zero, one_mul]
  have hCover (t : ℕ) (ht : 1 ≤ t) :
      ∃ z ∈ S.TL t, dist x z ≤ sp S.L S.k t / 2 ∧ p ⊆ closedBall z (sp S.L S.k t) := by
    obtain ⟨z, hz, hxZ⟩ := Δ_cover S.Lpos t x
    have hdz : dist x z ≤ sp S.L S.k t / 2 := Metric.mem_closedBall.mp hxZ
    have ha1 : sp S.L S.k 1 = (S.L : ℝ) * a0 S := by rw [SeqDom.sp_succ, ← ha₀]
    have h2 : 2 * a0 S ≤ sp S.L S.k t := by
      have hScale := S.sp_mono ht
      rw [ha1] at hScale
      calc
        2 * a0 S ≤ (S.L : ℝ) * a0 S :=
          mul_le_mul_of_nonneg_right (by linarith only [hL₃]) (a0_pos S).le
        _ ≤ sp S.L S.k t := hScale
    refine ⟨z, hz, hdz, fun y hy => Metric.mem_closedBall.mpr ?_⟩
    exact (dist_triangle y x z).trans (by linarith only [hclose y hy, hdz, h2])
  by_cases hFar : 1 ≤ m ∧ ∀ w ∈ S.Ω (m + 1), (D + 3) * sp S.L S.k m ≤ dist w x
  · obtain ⟨z, hz, hxZ, hp⟩ := hCover m hFar.1
    refine ⟨m, Or.inl rfl, hFar.1, hm, z, hz, hxZ, hp, ?_⟩
    intro q hq
    have hqZ := Metric.mem_closedBall.mp hq
    have hqX : dist q x < (D + 3) * sp S.L S.k m := by
      exact (dist_triangle q z x).trans_lt (by rw [dist_comm z x]; nlinarith only [hqZ, hxZ, ha m])
    exact ⟨S.layer_bonds_i hML hm (hΩ hxp) hqX, fun hIn => (hFar.2 q hIn).not_gt hqX⟩
  have hNear : ∃ w ∈ S.Ω (m + 1), dist w x < (D + 3) * sp S.L S.k m + a0 S := by
    by_cases h : m = 0
    · obtain ⟨w, hw, hIn⟩ := hZero h
      have hGap : 0 < (D + 3) * sp S.L S.k m := mul_pos (by linarith only [hD]) (ha m)
      refine ⟨w, by simpa only [h, zero_add] using hIn, (hclose w hw).trans_lt ?_⟩
      linarith only [hGap]
    · have hb : ¬ ∀ w ∈ S.Ω (m + 1), (D + 3) * sp S.L S.k m ≤ dist w x :=
        fun hw => hFar ⟨by omega, hw⟩
      push Not at hb
      obtain ⟨w, hw, hW⟩ := hb
      exact ⟨w, hw, hW.trans (lt_add_of_pos_right _ (a0_pos S))⟩
  obtain ⟨w, hw, hwX⟩ := hNear
  have ht : m + 1 ≤ S.k := by
    by_contra! h
    exact (Set.notMem_empty _ (S.Ω_top (m + 1) h ▸ hw)).elim
  obtain ⟨z, hz, hxZ, hp⟩ := hCover (m + 1) (by omega)
  refine ⟨m + 1, Or.inr rfl, by omega, ht, z, hz, hxZ, hp, ?_⟩
  rw [Nat.add_sub_cancel]
  exact critical_regular_next_ball S hDist hBudget ht hxOut hw hwX hxZ

variable {N : ℕ}
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

/-- The observation data needed for the local estimate at a plaquette
in its largest layer. -/
def CriticalRegularObservationAt (S : SeqDom) (D : ℝ)
    (p : Set Torus[S]) (m : ℕ) : Prop :=
  m ≤ S.k ∧ p ⊆ S.Ω m ∧ (∀ l ≤ S.k, p ⊆ S.Ω l → l ≤ m) ∧
    ∃ y ∈ p, y ∉ S.Ω (m + 1) ∧
      ∃ t, (t = m ∨ t = m + 1) ∧ 1 ≤ t ∧ t ≤ S.k ∧
        ∃ z ∈ S.TL t, dist y z ≤ sp S.L S.k t / 2 ∧ p ⊆ closedBall z (sp S.L S.k t) ∧
          closedBall z ((D + 2) * sp S.L S.k t) ⊆ S.Ω (t - 1) \ S.Ω (t + 1)

/-- A prescribed fine plaquette is read from its four scale-zero data rows. -/
theorem critical_regular_prescribed_plaquette_of_rows (S : SeqDom)
    (U : Config N (SequenceAverages.N0 S)) (V : LBond S → Matˣ) {ε₁ : ℝ}
    (i k : Fin 4) (x : Site (SequenceAverages.N0 S))
    (hOutside : ∀ a b, levelPoint S 0 (dataCorner S 0 i k x a b) ∉ S.Ω 1)
    (hEdge : ∀ ν z, S.ef z ∉ S.Ω 1 → S.ef (z + unit _ ν) ∉ S.Ω 1 →
      (ν = i ∧ (z = x ∨ z = x + unit _ k) ∨
        ν = k ∧ (z = x ∨ z = x + unit _ i)) →
      dataAtLevel S V 0 ν z = U ν z)
    (hReg : hs ((plaq (dataAtLevel S V 0) i k x : Mat) - 1) ≤ ε₁) :
    hs ((plaq U i k x : Mat) - 1) ≤ ε₁ := by
  have h0 : S.ef x ∉ S.Ω 1 := by
    change levelPoint S 0 x ∉ S.Ω 1
    simpa only [dataCorner, Bool.false_eq_true, ite_false, add_zero] using hOutside false false
  have hi : S.ef (x + unit _ i) ∉ S.Ω 1 := by
    change levelPoint S 0 (x + unit _ i) ∉ S.Ω 1
    simpa only [dataCorner, Bool.false_eq_true, ite_false, ite_true, add_zero] using hOutside true false
  have hk : S.ef (x + unit _ k) ∉ S.Ω 1 := by
    change levelPoint S 0 (x + unit _ k) ∉ S.Ω 1
    simpa only [dataCorner, Bool.false_eq_true, ite_false, ite_true, add_zero] using hOutside false true
  have hik' : S.ef (x + unit _ i + unit _ k) ∉ S.Ω 1 := by
    change levelPoint S 0 (x + unit _ i + unit _ k) ∉ S.Ω 1
    simpa only [dataCorner, ite_true] using hOutside true true
  have hki : S.ef (x + unit _ k + unit _ i) ∉ S.Ω 1 := by rwa [add_right_comm]
  have hP := SmallPlaquettes.plaq_congr (dataAtLevel S V 0) U i k x
    (hEdge i x h0 hi (Or.inl ⟨rfl, Or.inl rfl⟩))
    (hEdge k _ hi hik' (Or.inr ⟨rfl, Or.inr rfl⟩))
    (hEdge i _ hk hki (Or.inl ⟨rfl, Or.inr rfl⟩))
    (hEdge k x h0 hk (Or.inr ⟨rfl, Or.inl rfl⟩))
  rw [← hP]
  exact hReg

/-- A fine plaquette with no corner in the first domain is read directly
from the prescribed scale-zero data. -/
theorem critical_regular_prescribed_plaquette (S : SeqDom)
    (U : Config N (SequenceAverages.N0 S)) (V : LBond S → Matˣ) {ε₁ : ℝ}
    (hV : layerData S U = V) (hReg : RegularData S V ε₁)
    (i k : Fin 4) (x : Site (SequenceAverages.N0 S)) (hik : i ≠ k)
    (hOutside : ∀ a b, levelPoint S 0 (dataCorner S 0 i k x a b) ∉ S.Ω 1) :
    hs ((plaq U i k x : Mat) - 1) ≤ ε₁ := by
  classical
  have hData : IsDataPlaquette S 0 i k x :=
    ⟨Nat.zero_le _, hik, ⟨false, false, by rw [S.Ω_zero]; trivial⟩, hOutside⟩
  have hEdge (ν : Fin 4) (z : Site (SequenceAverages.N0 S))
      (hz : S.ef z ∉ S.Ω 1) (hz' : S.ef (z + unit _ ν) ∉ S.Ω 1) :
      dataAtLevel S V 0 ν z = U ν z := by
    have hPlus := RetainedInteriorStraddling.levelPoint_step S (j := 0) (Nat.zero_le S.k) z ν
    change S.ef (z + unit _ ν) = S.ef z + step S 0 ν at hPlus
    have hr : IsLayerBond S (0, S.ef z, ν) :=
      ⟨Nat.zero_le _, S.ef_mem_TL0 z, Or.inl (by rw [S.Ω_zero]; trivial), hz, hPlus ▸ hz'⟩
    change (if hq : IsLayerBond S (0, S.ef z, ν) then V ⟨_, hq⟩ else 1) = U ν z
    rw [dite_eq_left hr, ← hV, layerData_scale_zero U ⟨_, hr⟩ rfl]
    change U ν (crd S 0 (S.ef z)) = U ν z
    rw [crd_zero_emb S z]
  exact critical_regular_prescribed_plaquette_of_rows S U V i k x hOutside
    (fun ν z hz hz' _ => hEdge ν z hz hz') (hReg 0 i k x hData)

/-- Choose the largest layer containing the plaquette before selecting
its observation ball. The remaining plaquettes are in the prescribed
scale-zero data. -/
theorem critical_regular_plaquette_geometry_or_exterior (S : SeqDom) {D : ℝ} (hD : 0 ≤ D)
    (hRM : ((S.L : ℝ) + 1) * (D + 5) ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ))
    (i k : Fin 4) (x : Site (SequenceAverages.N0 S)) (hik : i ≠ k) :
    let p := Set.range fun a : Bool × Bool => levelPoint S 0 (dataCorner S 0 i k x a.1 a.2)
    (∀ a b, levelPoint S 0 (dataCorner S 0 i k x a b) ∉ S.Ω 1) ∨
    ∃ m, CriticalRegularObservationAt S D p m := by
  classical
  let p := Set.range fun a : Bool × Bool => levelPoint S 0 (dataCorner S 0 i k x a.1 a.2)
  by_cases hOutside : ∀ a b, levelPoint S 0 (dataCorner S 0 i k x a b) ∉ S.Ω 1
  · exact Or.inl hOutside
  push Not at hOutside
  obtain ⟨a, b, hab⟩ := hOutside
  let HasPlaq := fun l => p ⊆ S.Ω l
  let m := Nat.findGreatest HasPlaq S.k
  have hm : m ≤ S.k := Nat.findGreatest_le _
  have hP₀ : HasPlaq 0 := by rw [show HasPlaq 0 = (p ⊆ S.Ω 0) from rfl, S.Ω_zero]
                             exact Set.subset_univ _
  have hP : p ⊆ S.Ω m := Nat.findGreatest_spec (P := HasPlaq) (Nat.zero_le _) hP₀
  have hMax (l : ℕ) (hl : l ≤ S.k) (hp : p ⊆ S.Ω l) : l ≤ m := by
    by_contra! h
    exact Nat.findGreatest_is_greatest (P := HasPlaq) h hl hp
  have hCorner : ∃ y ∈ p, y ∉ S.Ω (m + 1) := by
    by_contra! h
    by_cases hm' : m + 1 ≤ S.k
    · have := hMax (m + 1) hm' h
      omega
    have hh : levelPoint S 0 (dataCorner S 0 i k x a b) ∈ S.Ω (m + 1) := h _ ⟨(a, b), rfl⟩
    rw [S.Ω_top (m + 1) (by omega)] at hh
    exact Set.notMem_empty _ hh
  obtain ⟨y, hy, hOut⟩ := hCorner
  have hClose (q : Torus[S]) (hq : q ∈ p) : dist q y ≤ a0 S := by
    obtain ⟨⟨a₀, b₀⟩, rfl⟩ := hq
    obtain ⟨⟨a₁, b₁⟩, rfl⟩ := hy
    have h := dist_dataCorners_le S (j := 0) (Nat.zero_le S.k) hik x a₀ b₀ a₁ b₁
    simpa only [sp, a0, pow_zero, one_mul] using h
  refine Or.inr ⟨m, hm, hP, hMax, y, hy, hOut, ?_⟩
  exact retained_critical_regular_observation S hD hRM hm p y hy hClose hP hOut
    (fun _ => ⟨levelPoint S 0 (dataCorner S 0 i k x a b), ⟨(a, b), rfl⟩, hab⟩)

/-- Choose the largest layer containing the plaquette before selecting
its observation ball. The remaining plaquettes are in the prescribed
scale-zero data. -/
theorem critical_regular_plaquette_geometry (S : SeqDom)
    (U : Config N (SequenceAverages.N0 S)) (V : LBond S → Matˣ) {ε₁ D : ℝ}
    (hV : layerData S U = V) (hReg : RegularData S V ε₁) (hD : 0 ≤ D)
    (hRM : ((S.L : ℝ) + 1) * (D + 5) ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ))
    (i k : Fin 4) (x : Site (SequenceAverages.N0 S)) (hik : i ≠ k) :
    let p := Set.range fun a : Bool × Bool => levelPoint S 0 (dataCorner S 0 i k x a.1 a.2)
    ((∀ a b, levelPoint S 0 (dataCorner S 0 i k x a b) ∉ S.Ω 1) ∧
      hs ((plaq U i k x : Mat) - 1) ≤ ε₁) ∨
    ∃ m, CriticalRegularObservationAt S D p m := by
  rcases critical_regular_plaquette_geometry_or_exterior S hD hRM i k x hik with hOut | hObs
  · exact Or.inl ⟨hOut, critical_regular_prescribed_plaquette S U V hV hReg i k x hik hOut⟩
  · exact Or.inr hObs

/-- The largest-layer local estimate controls every domain containing
the plaquette, in each domain's units. -/
theorem critical_regular_plaquettes_from_observations (S : SeqDom)
    (U : Config N (SequenceAverages.N0 S)) (V : LBond S → Matˣ) {ε₁ D c : ℝ}
    (hV : layerData S U = V) (hReg : RegularData S V ε₁) (hD : 0 ≤ D)
    (hc : 0 ≤ c) (hε₁ : ε₁ ≤ c)
    (hRM : ((S.L : ℝ) + 1) * (D + 5) ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ))
    (hLocal : ∀ i k x, i ≠ k → ∀ m,
      CriticalRegularObservationAt S D
        (Set.range fun a : Bool × Bool => levelPoint S 0 (dataCorner S 0 i k x a.1 a.2)) m →
      hs ((plaq U i k x : Mat) - 1) ≤ c * (a0 S / sp S.L S.k m) ^ 2) :
    ∀ j ≤ S.k, PlaqBoundHS U (S.ef ⁻¹' S.Ω j) (c * (a0 S / sp S.L S.k j) ^ 2) := by
  intro j hj i k x hx
  by_cases hik : i = k
  · subst k
    rw [plaq_self, Units.val_one, sub_self, CoreLean.SupportCont.hs_zero]
    exact mul_nonneg hc (sq_nonneg _)
  have hCorner (a b : Bool) : levelPoint S 0 (dataCorner S 0 i k x a b) ∈ S.Ω j := by
    change S.ef (dataCorner S 0 i k x a b) ∈ S.Ω j
    rcases hx with ⟨h₀, hi, hk, hik'⟩
    cases a <;> cases b
    · simpa only [Set.mem_preimage, dataCorner, Bool.false_eq_true, ite_false, add_zero] using h₀
    · simpa only [Set.mem_preimage, dataCorner, Bool.false_eq_true, ite_false, ite_true, add_zero] using hk
    · simpa only [Set.mem_preimage, dataCorner, Bool.false_eq_true, ite_false, ite_true, add_zero] using hi
    · simpa only [Set.mem_preimage, dataCorner, ite_true] using hik'
  rcases critical_regular_plaquette_geometry S U V hV hReg hD hRM i k x hik with
    ⟨hOut, hBound⟩ | ⟨m, hObs⟩
  · have hj₀ : j = 0 := by
      by_contra hj₀
      exact hOut false false (S.Ω_anti (by omega : 1 ≤ j) (hCorner _ _))
    simpa only [hj₀, show sp S.L S.k 0 = a0 S by simp [sp, a0], div_self (a0_pos S).ne',
      one_pow, mul_one] using hBound.trans hε₁
  · have hjm : j ≤ m := hObs.2.2.1 j hj (by rintro _ ⟨⟨a, b⟩, rfl⟩; exact hCorner a b)
    have hR := div_le_div_of_nonneg_left (a0_pos S).le (Lattices.sp_pos S.Lpos j) (S.sp_mono hjm)
    exact (hLocal i k x hik m hObs).trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (div_nonneg (a0_pos S).le (Lattices.sp_pos S.Lpos m).le) hR _) hc)

end

end CoreLean.RetainedVariational
