import CoreLean.P3B7
import CoreLean.RetainedCriticalRegularData
import CoreLean.RetainedSupportCovariance

/-! # `lem:layer-pair`(i), P3B8: the data of a field on a support are regular (`lem:two-minimisers`(i))

Let `W` be a support with the collar (`SupportCollar`) and `U` a gauge field whose plaquettes in `W ∩ Ω_i` are bounded
by `α₀(a₀/a_i)²`. A data plaquette `p'` of the layer `J` with corners in `W` is the plaquette of `M^J(U)` (its bonds with an
end in `Ω_J` are layer bonds, the others the averages of the preceding layer, which are bonds of `Γ_{J-1}`, read off by
`critical_regular_exterior_data_bond_layer`). For `J ≥ 1` the sites of the blocks of order `J` of its corners lie within
`(3/2)a_J` of each corner, in particular of a corner in `Ω_J`; by the separation (`(3/2)a_J < RL^{m_M}a_{J-1}`) they lie
in `Ω_{J-1}`, and in `W` by the collar (for `J = 1` the distance is at most `2a_1`, for `J ≥ 2` they lie in `Ω_1`).
`averaged_plaq_of_local` with `d = J - 1` gives the bound `2L²α₀`. For `J = 0` the data plaquette is a plaquette of `U`
with corners in `W`.
* `data_edge_eq_averaged`, `data_plaq_eq_averaged`, `plaq_region_corner_distance`, `supported_regular_data_of_plaq`. -/

namespace CoreLean.RetainedVariational

open Lattices SeqDom SequenceAverages SequenceIndex MultiscaleAverages
  RetainedGauge RetainedInteriorStraddling RelativeAverage AxialReference LatticePaths
  RegularAverages BlockPaths LatticeKappa RetainedInteriorParentChain Metric
  RetainedStraddlingRegularity RetainedRegionalRegularAverages RetainedAxialSmallness WalkLocal
  AxialStraightLattice BoxGeometry RetainedCloseTransports LevelsBridge
open scoped Matrix.Norms.L2Operator

noncomputable section

variable {N : ℕ}
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "Cfg[" S "]" => Config N (SequenceAverages.N0 S)
local notation "Fine[" S "]" => Site (SequenceAverages.N0 S)
local notation "Level[" S ", " j "]" => Site (nn (hS S) (SeqDom.mT S) (SeqDom.k S) j)
local notation "Torus[" S "]" => Tor (ellT (SeqDom.L S) (SeqDom.mT S))
local notation "logUnit" => fun g : Matˣ => LogM (g : Mat)

/-- A data bond near the domain of its layer is the bond of the averages. -/
theorem data_edge_eq_averaged (S : SeqDom) (U : Cfg[S])
    (hRM : 2 * S.L ≤ S.R * S.L ^ S.mM)
    {j : ℕ} (hj : j ≤ S.k) (i : Fin 4) (x : Level[S, j])
    (hOut : levelPoint S j x ∉ S.Ω (j + 1))
    (hOut' : levelPoint S j (x + unit _ i) ∉ S.Ω (j + 1))
    {y : Torus[S]} (hy : y ∈ S.Ω j)
    (hNear : dist (levelPoint S j x) y ≤ sp S.L S.k j)
    (hNear' : dist (levelPoint S j (x + unit _ i)) y ≤ sp S.L S.k j) :
    dataAtLevel S (layerData S U) j i x = averaged S U j i x := by
  classical
  have hc (hIn : levelPoint S j x ∈ S.Ω j ∨ levelPoint S j (x + unit _ i) ∈ S.Ω j) :
      IsLayerBond S (j, levelPoint S j x, i) := by
    unfold SequenceIndex.IsLayerBond
    rw [← levelPoint_step S hj]
    exact ⟨hj, levelPoint_mem_lattice S hj x, hIn, hOut, hOut'⟩
  cases j with
  | zero =>
    have hIn : levelPoint S 0 x ∈ S.Ω 0 := by rw [S.Ω_zero]; trivial
    exact criticalRegular_layer_read S U i x (hc (Or.inl hIn))
  | succ n =>
    by_cases hIn : levelPoint S (n + 1) x ∈ S.Ω (n + 1) ∨
        levelPoint S (n + 1) (x + unit _ i) ∈ S.Ω (n + 1)
    · have h := criticalRegular_layer_read S U i x (hc hIn)
      simpa only [layerConfig, dataAtLevel, dite_eq_left (hc hIn)] using h
    have hn : n < S.k := hj
    have hNo : ¬ IsLayerBond S (n + 1, levelPoint S (n + 1) x, i) := by
      intro h
      apply hIn
      rw [levelPoint_step S hj]
      exact h.2.2.1
    let z := up (hS S) S.mT S.k n x
    have hSize := RetainedInteriorAveragesStep.level_size S hn
    have hRoom : 4 * hS S + 2 ≤ nn (hS S) S.mT S.k n := by omega
    have hBoth := critical_regular_exterior_data_bond_layer S hRM hn x i
      (not_or.mp hIn).1 (not_or.mp hIn).2 hy hNear hNear'
    have hLocal (ν : Fin 4) (p : Level[S, n])
        (hp : Bm z (hS S) p ∨ Bp z (hS S) i p)
        (hp' : Bm z (hS S) (p + unit _ ν) ∨ Bp z (hS S) i (p + unit _ ν)) :
        layerConfig S (layerData S U) n ν p = averaged S U n ν p := by
      have hp₀ := hBoth p hp
      have hp₁ := hBoth _ hp'
      apply criticalRegular_layer_read S U
      unfold SequenceIndex.IsLayerBond
      rw [← levelPoint_step S hn.le]
      exact ⟨hn.le, hp₀.1.2, Or.inl hp₀.1.1, hp₀.2, hp₁.2⟩
    change (if hc' : IsLayerBond S (n + 1, levelPoint S (n + 1) x, i) then
      layerData S U ⟨_, hc'⟩ else Mcfg (hS S) S.mT S.k (fun _ => True) logUnit n
        (layerConfig S (layerData S U) n) i x) =
      Mcfg (hS S) S.mT S.k (fun _ => True) logUnit n (averaged S U n) i x
    rw [dite_eq_right hNo, Mcfg_LogM, Mcfg_LogM]
    exact avgM_local hRoom hLocal

/-- **A data plaquette is the plaquette of the averages.** -/
theorem data_plaq_eq_averaged (S : SeqDom) (U : Cfg[S])
    (hRM : 2 * S.L ≤ S.R * S.L ^ S.mM)
    (j : ℕ) (i k : Fin 4) (x : Level[S, j]) (hp : IsDataPlaquette S j i k x) :
    plaq (dataAtLevel S (layerData S U) j) i k x = plaq (averaged S U j) i k x := by
  obtain ⟨hj, hik, ⟨a, b, hIn⟩, hOut⟩ := hp
  let y := levelPoint S j (dataCorner S j i k x a b)
  have hNear (u v : Bool) :
      dist (levelPoint S j (dataCorner S j i k x u v)) y ≤ sp S.L S.k j :=
    dist_dataCorners_le S hj hik x u v a b
  have h := data_edge_eq_averaged S U hRM hj
  have h00 : levelPoint S j x ∉ S.Ω (j + 1) := by simpa [dataCorner] using hOut false false
  have h10 : levelPoint S j (x + unit _ i) ∉ S.Ω (j + 1) := by simpa [dataCorner] using hOut true false
  have h01 : levelPoint S j (x + unit _ k) ∉ S.Ω (j + 1) := by simpa [dataCorner] using hOut false true
  have h11 : levelPoint S j (x + unit _ i + unit _ k) ∉ S.Ω (j + 1) := by
    simpa [dataCorner] using hOut true true
  have d00 : dist (levelPoint S j x) y ≤ sp S.L S.k j := by simpa [dataCorner] using hNear false false
  have d10 : dist (levelPoint S j (x + unit _ i)) y ≤ sp S.L S.k j := by
    simpa [dataCorner] using hNear true false
  have d01 : dist (levelPoint S j (x + unit _ k)) y ≤ sp S.L S.k j := by
    simpa [dataCorner] using hNear false true
  have d11 : dist (levelPoint S j (x + unit _ i + unit _ k)) y ≤ sp S.L S.k j := by
    simpa [dataCorner] using hNear true true
  have h₁ := h i x h00 h10 hIn d00 d10
  have h₂ := h k (x + unit _ i) h10 h11 hIn d10 d11
  have h₃ := h i (x + unit _ k) h01 (by rwa [add_right_comm]) hIn d01 (by rwa [add_right_comm])
  have h₄ := h k x h00 h01 hIn d00 d01
  exact SmallPlaquettes.plaq_congr _ _ i k x h₁ h₂ h₃ h₄

/-- The sites of the region of a plaquette of the level `J` lie within `(3/2)a_J` of each of its corners. -/
theorem plaq_region_corner_distance (S : SeqDom) {J : ℕ} (hJ : J ≤ S.k) {μ ν : Fin 4} (hμν : μ ≠ ν)
    (y : Level[S, J]) (x : Fin 4 → ℤ) (hx : RegularAverages.InR (hS S) J μ ν 0 x) (a b : Bool) :
    dist (S.ef (img (hS S) (baseOf (hS S) S.mT S.k (fun σ => (y σ).val) J 0) 0 x))
      (levelPoint S J (dataCorner S J μ ν y a b)) ≤ 3 / 2 * sp S.L S.k J := by
  let c : Fin 4 → ℤ := fun σ => (y σ).val
  let base := baseOf (hS S) S.mT S.k c J
  have hc : base J = y := by
    funext σ
    simp [base, baseOf, c]
  have hBase : levelPoint S 0 (base 0) = levelPoint S J y := by
    rw [base_same_point' S c hJ (Nat.zero_le _)]
    exact congrArg (levelPoint S J) hc
  have hImg : img (hS S) (base 0) 0 x = ofs (base 0) x := by
    unfold img qt
    simp
  have hCorner : levelPoint S J (dataCorner S J μ ν y a b) =
      levelPoint S J y + (if a then SequenceIndex.step S J μ else 0) +
        (if b then SequenceIndex.step S J ν else 0) := by
    cases a <;> cases b <;> simp [dataCorner, levelPoint_step S hJ]
  change dist (levelPoint S 0 (img (hS S) (base 0) 0 x)) _ ≤ _
  rw [hImg, levelPoint_ofs S (Nat.zero_le _), hBase, hCorner, dist_eq_norm]
  rw [show ∀ P f A B : Torus[S], (P + f) - (P + A + B) = f - A - B from fun P f A B => by abel]
  have hs₀ := Lattices.sp_pos (k := S.k) S.Lpos 0
  have hspJ : sp S.L S.k J = (S.L : ℝ) ^ J * sp S.L S.k 0 := by
    simp only [Lattices.sp, pow_zero, one_mul]
  have hsJ := Lattices.sp_pos (k := S.k) S.Lpos J
  refine (pi_norm_le_iff_of_nonneg (mul_nonneg (by norm_num) hsJ.le)).2 fun σ => ?_
  let e : ℝ := (if a ∧ σ = μ then (S.L : ℝ) ^ J else 0) + (if b ∧ σ = ν then (S.L : ℝ) ^ J else 0)
  have hstep (κ : Fin 4) : SequenceIndex.step S J κ σ =
      (((if σ = κ then (S.L : ℝ) ^ J * sp S.L S.k 0 else 0) : ℝ) : AddCircle (ellT S.L S.mT)) := by
    unfold SequenceIndex.step
    split_ifs <;> simp [hspJ]
  have hEq : ((fun ν' => ((((x ν' : ℤ) : ℝ) * sp S.L S.k 0 : ℝ) : AddCircle (ellT S.L S.mT))) -
      (if a then SequenceIndex.step S J μ else 0) - (if b then SequenceIndex.step S J ν else 0)) σ =
      (((((x σ : ℤ) : ℝ) - e) * sp S.L S.k 0 : ℝ) : AddCircle (ellT S.L S.mT)) := by
    have hite (p : Bool) (f : Torus[S]) : (if p then f else 0) σ = if p then f σ else 0 := by
      cases p <;> rfl
    rw [Pi.sub_apply, Pi.sub_apply, hite, hite, hstep, hstep]
    simp only [e]
    cases a <;> cases b <;> by_cases h1 : σ = μ <;> by_cases h2 : σ = ν <;>
      simp only [h1, h2, ite_true, ite_false, Bool.false_eq_true, and_true, and_false, true_and, false_and,
        add_zero, zero_add, sub_zero, AddCircle.coe_sub, AddCircle.coe_add, sub_mul, add_mul, zero_mul,
        AddCircle.coe_zero, sub_sub, hμν, Ne.symm hμν, ↓reduceIte]
  rw [hEq]
  refine (Lattices.norm_coe_le _).trans ?_
  rw [abs_mul, abs_of_pos hs₀, hspJ, ← mul_assoc]
  refine mul_le_mul_of_nonneg_right ?_ hs₀.le
  have hL : ((Lz (hS S) : ℤ) : ℝ) = S.L := by
    simp only [Lz, Int.cast_add, Int.cast_mul, Int.cast_ofNat, Int.cast_natCast]
    exact_mod_cast (L_eq S).symm
  have hH₀ : 2 * Hw (hS S) J 0 = Lz (hS S) ^ J - 1 := by simpa using two_Hw (hS S) J 0
  have hH : 2 * (Hw (hS S) J 0 : ℝ) = (S.L : ℝ) ^ J - 1 := by
    rw [← hL]; exact_mod_cast hH₀
  have hPow : (0 : ℝ) ≤ (S.L : ℝ) ^ J := by positivity
  have hLow : -(Hw (hS S) J 0 : ℝ) ≤ (x σ : ℝ) := by exact_mod_cast (hx σ).1
  have hUp := (hx σ).2
  rw [abs_le]
  by_cases h1 : σ = μ
  · subst σ
    have hU' : (x μ : ℝ) ≤ (S.L : ℝ) ^ J + (Hw (hS S) J 0 : ℝ) := by
      have h' : x μ ≤ Lz (hS S) ^ J + Hw (hS S) J 0 := by simpa using hUp
      rw [← hL]; exact_mod_cast h'
    have hν : ¬ ν = μ := fun h => hμν h.symm
    cases a <;> cases b <;> simp only [e, hμν, hν, and_true, and_false, Bool.false_eq_true, false_and,
      true_and, ite_true, ite_false, add_zero, zero_add, ↓reduceIte] <;> constructor <;> linarith
  · by_cases h2 : σ = ν
    · subst σ
      have hU' : (x ν : ℝ) ≤ (S.L : ℝ) ^ J + (Hw (hS S) J 0 : ℝ) := by
        have h' : x ν ≤ Lz (hS S) ^ J + Hw (hS S) J 0 := by simpa using hUp
        rw [← hL]; exact_mod_cast h'
      cases a <;> cases b <;> simp only [e, h1, and_true, and_false, Bool.false_eq_true, false_and,
        true_and, ite_true, ite_false, add_zero, zero_add] <;> constructor <;> linarith
    · have hU' : (x σ : ℝ) ≤ (Hw (hS S) J 0 : ℝ) := by
        have := hUp
        simp only [h1, h2, or_self, ite_false, zero_add] at this
        exact_mod_cast this
      simp only [e, h1, h2, and_false, ite_false, add_zero, sub_zero]
      constructor <;> linarith

/-- **`lem:two-minimisers`(i) on a support** (see the module documentation). -/
theorem supported_regular_data_of_plaq [NeZero N] (G : GaugeGroup N) (hGc : IsClosed G.mats) (h : ℕ)
    (hh : 1 ≤ h) :
    ∃ c : ℝ, 0 < c ∧ ∀ (T : SeqDom), hS T = h → ∀ (W : Set Fine[T]), SupportCollar T W →
      2 * T.L ≤ T.R * T.L ^ T.mM → ∀ (U : Cfg[T]), LatticeKappa.IsGField G U → ∀ α₀ : ℝ, 0 ≤ α₀ →
      (T.L : ℝ) ^ 2 * α₀ ≤ c →
      (∀ i μ ν x, μ ≠ ν → PlaqIn (T.ef ⁻¹' T.Ω i ∩ W) μ ν x →
        hs ((plaq U μ ν x : Mat) - 1) ≤ α₀ * (a0 T / sp T.L T.k i) ^ 2) →
      SupportedRegularData T W (layerData T U) (2 * ((T.L : ℝ) ^ 2 * α₀)) := by
  obtain ⟨c, hc, hReg⟩ := retained_regional_plaq_averages G hGc h hh
  refine ⟨c, hc, ?_⟩
  intro T hTh W hW hRM U hU α₀ hα₀ hαc hPl J μ ν y hp hw
  have hRegional : RegionalPlaqAveragesAt G (hS T) c := by rw [hTh]; exact hReg
  have hInj : Function.Injective T.ef := fun x y h =>
    (crd_zero_emb T x).symm.trans ((congrArg (crd T 0) h).trans (crd_zero_emb T y))
  have hL1 : (1 : ℝ) ≤ (T.L : ℝ) ^ 2 := one_le_pow₀ (by exact_mod_cast T.Lpos)
  have hLα : α₀ ≤ 2 * ((T.L : ℝ) ^ 2 * α₀) := by nlinarith
  rw [data_plaq_eq_averaged T U hRM J μ ν y hp]
  obtain ⟨hJ, hμν, ⟨a, b, hIn⟩, -⟩ := hp
  rcases Nat.eq_zero_or_pos J with rfl | hJpos
  · change hs ((plaq U μ ν y : Mat) - 1) ≤ _
    have hcorner (a b : Bool) : dataCorner T 0 μ ν y a b ∈ W := by
      obtain ⟨w, hwW, he⟩ := hw a b
      have hw' : w = dataCorner T 0 μ ν y a b := hInj he
      exact hw' ▸ hwW
    have hΩ (z : Fine[T]) : z ∈ T.ef ⁻¹' T.Ω 0 := by
      change T.ef z ∈ T.Ω 0
      rw [T.Ω_zero]; trivial
    have hPI : PlaqIn (T.ef ⁻¹' T.Ω 0 ∩ W) μ ν y := by
      refine ⟨⟨hΩ _, ?_⟩, ⟨hΩ _, ?_⟩, ⟨hΩ _, ?_⟩, ⟨hΩ _, ?_⟩⟩
      · simpa [dataCorner] using hcorner false false
      · simpa [dataCorner] using hcorner true false
      · simpa [dataCorner] using hcorner false true
      · simpa [dataCorner] using hcorner true true
    have hb := hPl 0 μ ν y hμν hPI
    have ha : a0 T / sp T.L T.k 0 = 1 := by
      rw [← show sp T.L T.k 0 = a0 T by simp [sp, a0]]
      exact div_self (Lattices.sp_pos (k := T.k) T.Lpos 0).ne'
    rw [ha, one_pow, mul_one] at hb
    exact hb.trans hLα
  · obtain ⟨d, rfl⟩ : ∃ d, J = d + 1 := ⟨J - 1, by omega⟩
    have hq : levelPoint T (d + 1) (dataCorner T (d + 1) μ ν y a b) ∈ T.Ω (d + 1) := hIn
    have hsp : sp T.L T.k (d + 1) = T.L * sp T.L T.k d := by
      simp only [Lattices.sp, pow_succ]; ring
    have hspd := Lattices.sp_pos (k := T.k) T.Lpos d
    have hRMr : 2 * (T.L : ℝ) ≤ ((T.R * T.L ^ T.mM : ℕ) : ℝ) := by exact_mod_cast hRM
    have hLpos : (0 : ℝ) < T.L := by exact_mod_cast T.Lpos
    refine (averaged_plaq_of_local T U hRegional hU hα₀ hαc hJ y hμν (d := d) le_rfl
      (T.ef ⁻¹' T.Ω d ∩ W) ?_ (fun ν' κ x hne hx => hPl d ν' κ x hne hx))
    intro x hx
    have hdist := plaq_region_corner_distance T hJ hμν y x hx a b
    set s := img (hS T) (baseOf (hS T) T.mT T.k (fun σ => (y σ).val) (d + 1) 0) 0 x
    have hsΩ : T.ef s ∈ T.Ω d := by
      rcases Nat.eq_zero_or_pos d with rfl | hd
      · rw [T.Ω_zero]; trivial
      · by_contra hns
        have hk : d < T.k := by omega
        have hsep := T.sep d hd hk ⟨_, hns⟩ ⟨_, hq⟩
        have h2 := setDist_le (show T.ef s ∈ (T.Ω d)ᶜ from hns) hq
        have h3 : 3 / 2 * sp T.L T.k (d + 1) < ((T.R * T.L ^ T.mM : ℕ) : ℝ) * sp T.L T.k d := by
          rw [hsp]; nlinarith
        linarith
    refine ⟨hsΩ, ?_⟩
    rcases Nat.eq_zero_or_pos d with rfl | hd
    · refine hW s _ hq (hdist.trans ?_)
      have := Lattices.sp_pos (k := T.k) T.Lpos 1
      linarith
    · refine hW s (T.ef s) (T.Ω_anti (by omega) hsΩ) ?_
      rw [dist_self]
      exact mul_nonneg (by norm_num) (Lattices.sp_pos T.Lpos _).le

end

end CoreLean.RetainedVariational
