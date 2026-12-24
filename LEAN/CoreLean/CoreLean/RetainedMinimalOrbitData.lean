module

public import CoreLean.RetainedDataExtension
public import CoreLean.RetainedMinimalOrbitStatement

@[expose] public section

/-! The compatible data on the truncated sequences for the minimal-orbit induction. -/

namespace CoreLean.RetainedVariational

open Lattices SeqDom SequenceAverages SequenceIndex MultiscaleAverages LatticePaths RetainedGauge
open scoped Matrix.Norms.L2Operator

noncomputable section

variable {N : ℕ} [NeZero N]
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => Matˣ
local notation "Fine[" S "]" => Site (SequenceAverages.N0 S)
local notation "Level[" S ", " j "]" => Site (nn (hS S) (SeqDom.mT S) (SeqDom.k S) j)
local notation "Torus[" S "]" => Tor (ellT (SeqDom.L S) (SeqDom.mT S))

/-- The original small plaquette bound in the neighbourhood of every
layer boundary still encountered in the descending construction. -/
def PrefixBoundaryRegular (S : SeqDom) (m : ℕ) (V : LBond (S.truncate m) → GLN) (ε : ℝ) : Prop :=
  ∀ t, 1 ≤ t → t ≤ m → ∀ l i k (x : Level[S, l]), IsDataPlaquette (S.truncate m) l i k x →
    (∃ a b, levelPoint S l (dataCorner S l i k x a b) ∈ dataExtensionBoundary S t) →
    hs ((plaq (dataAtLevel (S.truncate m) V l) i k x : Mat) - 1) ≤ ε

/-- The data carried by one descent, including the last average used
when passing back to the larger truncation. -/
def MinimalOrbitDataDescent (G : GaugeGroup N) (S : SeqDom) (j : ℕ)
    (V : LBond (S.truncate (j + 1)) → GLN) (W : LBond (S.truncate j) → GLN)
    (C₁ ε : ℝ) : Prop :=
  ∃ u : Fine[S] → GLN, (∀ x, u x ∈ G.carrier) ∧
    (∀ c : LBond (S.truncate (j + 1)), c.scale ≤ j →
      ∃ d : LBond (S.truncate j), d.val = c.val ∧ W d = gaugeLayerData (S.truncate (j + 1)) V u c) ∧
    ∀ c : LBond (S.truncate (j + 1)), c.scale = j + 1 →
      ‖((dataExtensionAverage S j W c * (gaugeLayerData (S.truncate (j + 1)) V u c)⁻¹ : GLN) :
        Mat) - 1‖ ≤ C₁ * ε

/-- The padded data family up to a given terminal truncation. -/
structure MinimalOrbitDataFamily (G : GaugeGroup N) (S : SeqDom) (m : ℕ)
    (V : LBond (S.truncate m) → GLN) (εOuter ε C₁ : ℝ) where
  data : ∀ l : ℕ, LBond (S.truncate l) → GLN
  terminal : data m = V
  group : ∀ l ≤ m, ∀ c, data l c ∈ G.carrier
  regular : ∀ l ≤ m, RegularData (S.truncate l) (data l) εOuter
  boundary : ∀ l ≤ m, PrefixBoundaryRegular S l (data l) ε
  descent : ∀ j < m, MinimalOrbitDataDescent G S j (data (j + 1)) (data j) C₁ ε

/-- A plaquette near an earlier boundary lies outside the two-spacing
neighbourhood of the removed domain. -/
theorem minimalOrbit_earlier_boundary_far (S : SeqDom) {j t l : ℕ} (hj : j < S.k)
    (ht : 1 ≤ t) (htj : t ≤ j) (hl : l ≤ j)
    (hRM : 4 * S.L ≤ S.R * S.L ^ S.mM) {i k : Fin 4} (hik : i ≠ k) (x : Level[S, l])
    (hBoundary : ∃ a b, levelPoint S l (dataCorner S l i k x a b) ∈ dataExtensionBoundary S t) :
    ∀ a b, levelPoint S l (dataCorner S l i k x a b) ∉
      dataExtensionNear S (S.Ω (j + 1)) (2 * sp S.L S.k (j + 1)) := by
  obtain ⟨a, b, hNear⟩ := hBoundary
  let p := levelPoint S l (dataCorner S l i k x a b)
  obtain ⟨z, hz, hzp⟩ := hNear.2
  have hzj : z ∈ (S.Ω j)ᶜ := fun h => hz (S.Ω_anti htj h)
  intro a' b' hout
  let q := levelPoint S l (dataCorner S l i k x a' b')
  obtain ⟨y, hy, hqy⟩ := hout
  let aⱼ := sp S.L S.k j
  have hP : dist z p ≤ 4 * aⱼ := by
    rw [dist_comm]
    exact hzp.trans (mul_le_mul_of_nonneg_left (S.sp_mono htj) (by norm_num))
  have hQ : dist p q ≤ aⱼ :=
    (dist_dataCorners_le S (hl.trans hj.le) hik x a b a' b').trans (S.sp_mono hl)
  have hY : dist q y ≤ 2 * ((S.L : ℝ) * aⱼ) := by
    simpa only [SeqDom.sp_succ, aⱼ] using hqy
  have hSum : dist z y ≤ 4 * aⱼ + (aⱼ + 2 * ((S.L : ℝ) * aⱼ)) :=
    (dist_triangle z p y).trans (add_le_add hP ((dist_triangle p q y).trans (add_le_add hQ hY)))
  have hL : (3 : ℝ) ≤ S.L := by exact_mod_cast S.three_le_L
  have hR : (4 : ℝ) * S.L ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ) := by exact_mod_cast hRM
  have hBound : dist z y ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ) * aⱼ := calc
    _ ≤ (5 + 2 * (S.L : ℝ)) * aⱼ := hSum.trans_eq (by ring)
    _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith only [hL, hR]) (Lattices.sp_pos S.Lpos _).le
  exact (not_lt_of_ge ((setDist_le hzj hy).trans hBound))
    (S.sep j (ht.trans htj) hj ⟨z, hzj⟩ ⟨y, hy⟩)

/-- The exact exterior conjugacy in the data extension preserves the
boundary tolerance needed at all the remaining layers. -/
theorem minimalOrbit_prefixBoundaryRegular_of_exterior {G : GaugeGroup N} (S : SeqDom)
    {j : ℕ} (hj : j < S.k) (hRM : 4 * S.L ≤ S.R * S.L ^ S.mM)
    (V : LBond (S.truncate (j + 1)) → GLN) (W : LBond (S.truncate j) → GLN)
    (u : Fine[S] → GLN) (hu : ∀ x, u x ∈ G.carrier)
    {ε : ℝ} (hV : PrefixBoundaryRegular S (j + 1) V ε)
    (hCov : ∀ l i k (x : Level[S, l]), IsDataPlaquette (S.truncate j) l i k x →
      (∀ a b, levelPoint S l (dataCorner S l i k x a b) ∉
        dataExtensionNear S (S.Ω (j + 1)) (2 * sp S.L S.k (j + 1))) →
      IsDataPlaquette (S.truncate (j + 1)) l i k x ∧
      let uₓ := u (crd S 0 (levelPoint S l x))
      plaq (dataAtLevel (S.truncate j) W l) i k x =
        uₓ * plaq (dataAtLevel (S.truncate (j + 1)) V l) i k x * uₓ⁻¹) :
    PrefixBoundaryRegular S j W ε := by
  intro t ht htj l i k x hData hBoundary
  have hl : l ≤ j := by
    obtain ⟨a, b, ha⟩ := hData.2.2.1
    by_contra! h
    change levelPoint S l (dataCorner S l i k x a b) ∈ (S.truncate j).Ω l at ha
    rw [S.truncate_Ω_of_lt h] at ha
    exact Set.notMem_empty _ ha
  have hFar := minimalOrbit_earlier_boundary_far S hj ht htj hl hRM hData.2.1 x hBoundary
  obtain ⟨hOld, heq⟩ := hCov l i k x hData hFar
  rw [heq]
  change hs (Ad (u (crd S 0 (levelPoint S l x)))
    (plaq (dataAtLevel (S.truncate (j + 1)) V l) i k x : Mat) - 1) ≤ ε
  rw [Ad_sub_one, GaugeGroup.hs_Ad (hu _)]
  exact hV t ht (htj.trans j.le_succ) l i k x hOld hBoundary

private def minimalOrbitDataFamily_initial (G : GaugeGroup N) (S : SeqDom)
    (V : LBond (S.truncate 0) → GLN) {εOuter ε C₁ : ℝ}
    (hV : ∀ c, V c ∈ G.carrier) (hReg : RegularData (S.truncate 0) V εOuter)
    (hBoundary : PrefixBoundaryRegular S 0 V ε) :
    MinimalOrbitDataFamily G S 0 V εOuter ε C₁ := by
  let data (l : ℕ) : LBond (S.truncate l) → GLN :=
    if he : l = 0 then Eq.ndrec (motive := fun m => LBond (S.truncate m) → GLN) V he.symm
    else fun _ => 1
  have hZero : data 0 = V := by simp only [data, dite_eq_left rfl]
  refine ⟨data, hZero, ?_, ?_, ?_, ?_⟩
  · intro l hl c
    have he : l = 0 := Nat.eq_zero_of_le_zero hl
    subst l
    rw [hZero]
    exact hV c
  · intro l hl
    have he : l = 0 := Nat.eq_zero_of_le_zero hl
    subst l
    simpa only [hZero] using hReg
  · intro l hl
    have he : l = 0 := Nat.eq_zero_of_le_zero hl
    subst l
    simpa only [hZero] using hBoundary
  · intro l hl
    exact (Nat.not_lt_zero l hl).elim

private def minimalOrbitDataFamily_extend (G : GaugeGroup N) (S : SeqDom) {j : ℕ}
    (V : LBond (S.truncate (j + 1)) → GLN) (W : LBond (S.truncate j) → GLN)
    {εOuter ε C₁ : ℝ} (F : MinimalOrbitDataFamily G S j W εOuter ε C₁)
    (hV : ∀ c, V c ∈ G.carrier) (hReg : RegularData (S.truncate (j + 1)) V εOuter)
    (hBoundary : PrefixBoundaryRegular S (j + 1) V ε)
    (hStep : MinimalOrbitDataDescent G S j V W C₁ ε) :
    MinimalOrbitDataFamily G S (j + 1) V εOuter ε C₁ := by
  let data (l : ℕ) : LBond (S.truncate l) → GLN :=
    if he : l = j + 1 then Eq.ndrec (motive := fun m => LBond (S.truncate m) → GLN) V he.symm
    else F.data l
  have hTop : data (j + 1) = V := by simp only [data, dite_eq_left rfl]
  have hBelow (l : ℕ) (hl : l ≤ j) : data l = F.data l := by
    simp only [data, dite_eq_right (Nat.ne_of_lt (Nat.lt_succ_of_le hl))]
  refine ⟨data, hTop, ?_, ?_, ?_, ?_⟩
  · intro l hl c
    rcases hl.lt_or_eq with hlt | he
    · rw [hBelow l (Nat.le_of_lt_succ hlt)]
      exact F.group l (Nat.le_of_lt_succ hlt) c
    · subst l
      rw [hTop]
      exact hV c
  · intro l hl
    rcases hl.lt_or_eq with hlt | he
    · rw [hBelow l (Nat.le_of_lt_succ hlt)]
      exact F.regular l (Nat.le_of_lt_succ hlt)
    · subst l
      simpa only [hTop] using hReg
  · intro l hl
    rcases hl.lt_or_eq with hlt | he
    · rw [hBelow l (Nat.le_of_lt_succ hlt)]
      exact F.boundary l (Nat.le_of_lt_succ hlt)
    · subst l
      simpa only [hTop] using hBoundary
  · intro l hl
    rcases (Nat.le_of_lt_succ hl).lt_or_eq with hlt | he
    · rw [hBelow (l + 1) (Nat.succ_le_of_lt hlt), hBelow l hlt.le]
      exact F.descent l hlt
    · subst l
      rw [hTop, hBelow j le_rfl, F.terminal]
      exact hStep

/-- The descending sequence of prescribed data for the minimal-orbit
induction, with one uniform tolerance at all earlier boundaries. -/
theorem retained_minimal_orbit_data_family [NeZero N] (G : GaugeGroup N) (hGc : IsClosed G.mats)
    (L : ℕ) (hL : 3 ≤ L) :
    ∃ cEx CB C₁ : ℝ, 0 < cEx ∧ 1 ≤ CB ∧ 0 < C₁ ∧
      ∀ (S : SeqDom), S.L = L → 4 * S.L ≤ S.R * S.L ^ S.mM →
      ∀ (V : LBond (S.truncate S.k) → GLN), (∀ c, V c ∈ G.carrier) →
      ∀ ε : ℝ, 0 ≤ ε → ε ≤ cEx → RegularData (S.truncate S.k) V ε →
      Nonempty (MinimalOrbitDataFamily G S S.k V (CB * ε) ε C₁) := by
  obtain ⟨cEx, Cax, C3, hc, hCax, hC3, hExtend⟩ := retained_data_extension G hGc L hL
  let CB := 1 + 4 * Cax * (L : ℝ)^2
  let C₁ := 4 * (L : ℝ) * C3 * Cax * (L : ℝ)^2
  have hL₀ : 0 < (L : ℝ) := Nat.cast_pos.mpr (by omega)
  have hCB : 1 ≤ CB := le_add_of_nonneg_right (by positivity)
  have hC₁ : 0 < C₁ := by dsimp only [C₁]; positivity
  refine ⟨cEx, CB, C₁, hc, hCB, hC₁, ?_⟩
  intro S hSL hRM V hV ε hε hεc hReg
  let εOuter := CB * ε
  have hεOuter : ε ≤ εOuter := le_mul_of_one_le_left hε hCB
  have hDown : ∀ m ≤ S.k, ∀ Z : LBond (S.truncate m) → GLN, (∀ c, Z c ∈ G.carrier) →
      RegularData (S.truncate m) Z εOuter → PrefixBoundaryRegular S m Z ε →
      Nonempty (MinimalOrbitDataFamily G S m Z εOuter ε C₁) := by
    intro m
    induction m with
    | zero =>
      intro _ Z hZ hR hB
      exact ⟨minimalOrbitDataFamily_initial G S Z hZ hR hB⟩
    | succ j ih =>
      intro hj Z hZ hR hB
      have hjk : j < S.k := Nat.lt_of_succ_le hj
      obtain ⟨u, W, hu, hW, _, _, hKeep, _, hRegW, hCov, hAvg⟩ :=
        hExtend S hSL hRM j hjk Z hZ εOuter ε hε (le_min hεOuter hεc) hR (hB _ (by omega) le_rfl)
      have hRegW' : RegularData (S.truncate j) W εOuter := by
        change RegularData (S.truncate j) W (max εOuter εOuter) at hRegW
        rwa [max_self] at hRegW
      have hBoundW := minimalOrbit_prefixBoundaryRegular_of_exterior S hjk hRM Z W u hu hB hCov
      obtain ⟨F⟩ := ih hjk.le W hW hRegW' hBoundW
      have hStep : MinimalOrbitDataDescent G S j Z W C₁ ε := ⟨u, hu, hKeep, hAvg⟩
      exact ⟨minimalOrbitDataFamily_extend G S Z W F hZ hR hB hStep⟩
  exact hDown S.k le_rfl V hV (fun l i k x hp => (hReg l i k x hp).trans hεOuter)
    (fun _ _ _ l i k x hp _ => hReg l i k x hp)

end

end CoreLean.RetainedVariational
