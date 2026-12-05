import CoreLean.RetainedBackgroundMovedDataBound
import CoreLean.RetainedCriticalRegularData
import CoreLean.RetainedSupportDataLocality

/-! Real regularity of the actual exponentially moved layer data. -/
namespace CoreLean.RetainedVariational

open Lattices SeqDom SequenceAverages SequenceIndex MultiscaleAverages LatticePaths
  LatticeKappa RetainedGauge RelativeAverage RetainedAxialSmallness RetainedInteriorAveragesStep
  BlockPaths RegularAverages AxialReference StraightExtension RetainedInteriorStraddling NormedSpace
  RetainedInteriorParentChain
open scoped Matrix.Norms.L2Operator

noncomputable section

variable {N : ℕ} [NeZero N] {G : GaugeGroup N}
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "Rows[" S "]" => (LBond S → Mat)
local notation "Level[" S ", " j "]" => Site (nn (hS S) (SeqDom.mT S) (SeqDom.k S) j)
local notation "Torus[" S "]" => Tor (ellT (SeqDom.L S) (SeqDom.mT S))
local notation "logUnit" => fun W : Matˣ => LogM (W : Mat)

omit [NeZero N] in
private theorem background_direct_data_bound {S : SeqDom} (V₀ : LBond S → Matˣ)
    (hV : ∀ c, V₀ c ∈ G.carrier) (B : Rows[S]) (hB : ‖B‖ ≤ 1) (c : LBond S) :
    ‖(retainedBackgroundMovedData V₀ B c : Mat) - (V₀ c : Mat)‖ ≤ 2 * ‖B‖ := by
  have hRow : ‖B c‖ ≤ ‖B‖ := (pi_norm_le_iff_of_nonneg (norm_nonneg B)).1 le_rfl c
  simp only [retainedBackgroundMovedData, Units.val_mul, expU_val]
  rw [show exp (Complex.I • B c) * (V₀ c : Mat) - (V₀ c : Mat) =
    1 * (exp (Complex.I • B c) - 1) * (V₀ c : Mat) by rw [one_mul, Matrix.sub_mul, one_mul]]
  rw [opNorm_unitary_mul _ _ _ (Submonoid.one_mem _) (G.unitary _ (hV c))]
  refine (BakerCampbellHausdorff.norm_exp_sub_one_le ℂ _).trans ?_
  rw [norm_smul, Complex.norm_I, one_mul]
  exact (exp_sub_one_le_two_mul' (norm_nonneg _) (hRow.trans hB)).trans
    (mul_le_mul_of_nonneg_left hRow (by norm_num))

/-- Real exponential moves preserve data regularity on a wide support.
The exterior edge evaluates its actual one-step average inside the support. -/
theorem retained_background_moved_data_regular_on (G : GaugeGroup N) (hGc : IsClosed G.mats)
    (L : ℕ) :
    ∃ r C_d' : ℝ, 0 < r ∧ 5 ≤ C_d' ∧
    ∀ (S : SeqDom), S.L = L → 2 * S.L ≤ S.R * S.L ^ S.mM →
    ∀ (W : Set (Torus[S])), S.IsWide W →
    ∀ (V₀ : LBond S → Matˣ) (ε : ℝ), 0 ≤ ε → ε ≤ r → RegularDataOn S W V₀ ε →
      (∀ c, V₀ c ∈ G.carrier) →
    ∀ (B : Rows[S]), ‖B‖ ≤ ε → (∀ c, B c ∈ G.lie) →
      (∀ c, retainedBackgroundMovedData V₀ B c ∈ G.carrier) ∧
      RegularDataOn S W (retainedBackgroundMovedData V₀ B) (C_d' * ε) := by
  let h := (L - 1) / 2
  obtain ⟨r₀,C,hr₀,hC,hStep⟩ := retained_background_one_step_data_bound (G := G) hGc h
  let r := min r₀ 1
  let E := max 2 (3 * C)
  let C_d' := 1 + 4 * E
  have hE : 0 ≤ E := (by norm_num : (0 : ℝ) ≤ 2).trans (le_max_left _ _)
  refine ⟨r,C_d',lt_min hr₀ zero_lt_one,by unfold C_d'; linarith only [le_max_left (2 : ℝ) (3 * C)],?_⟩
  intro S hSL hRM W hW V₀ ε hε hεr hReg hV₀ B hB hBL
  let V := retainedBackgroundMovedData V₀ B
  have hh : hS S = h := by rw [hS,hSL]
  have hV (c : LBond S) : V c ∈ G.carrier :=
    G.carrier.mul_mem (exp_mem_of_lie G (hBL c)) (hV₀ c)
  have hDirect (c : LBond S) : ‖(V c : Mat) - (V₀ c : Mat)‖ ≤ E * ε :=
    (background_direct_data_bound V₀ hV₀ B (hB.trans (hεr.trans (min_le_right _ _))) c).trans
      (mul_le_mul (le_max_left _ _) hB (norm_nonneg _) hE)
  have hEdge {j : ℕ} (hj : j ≤ S.k) (i : Fin 4) (x : Level[S,j])
      (hOut : levelPoint S j x ∉ S.Ω (j + 1))
      (hOut' : levelPoint S j (x + unit _ i) ∉ S.Ω (j + 1))
      {y : Torus[S]} (hy : y ∈ S.Ω j)
      (hNear : dist (levelPoint S j x) y ≤ sp S.L S.k j)
      (hNear' : dist (levelPoint S j (x + unit _ i)) y ≤ sp S.L S.k j) :
      dataAtLevel S V₀ j i x ∈ G.carrier ∧ dataAtLevel S V j i x ∈ G.carrier ∧
      ‖(dataAtLevel S V j i x : Mat) - (dataAtLevel S V₀ j i x : Mat)‖ ≤ E * ε := by
    classical
    have hc (hIn : levelPoint S j x ∈ S.Ω j ∨ levelPoint S j (x + unit _ i) ∈ S.Ω j) :
        SequenceIndex.IsLayerBond S (j, levelPoint S j x, i) := by
      unfold SequenceIndex.IsLayerBond
      rw [← levelPoint_step S hj]
      exact ⟨hj, levelPoint_mem_lattice S hj x, hIn, hOut, hOut'⟩
    cases j with
    | zero =>
      have hIn : levelPoint S 0 x ∈ S.Ω 0 := by rw [S.Ω_zero]; trivial
      have hc₀ := hc (Or.inl hIn)
      simpa only [dataAtLevel, layerConfig, dite_eq_left hc₀] using
        And.intro (hV₀ ⟨_,hc₀⟩) (And.intro (hV ⟨_,hc₀⟩) (hDirect ⟨_,hc₀⟩))
    | succ n =>
      by_cases hIn : levelPoint S (n + 1) x ∈ S.Ω (n + 1) ∨
          levelPoint S (n + 1) (x + unit _ i) ∈ S.Ω (n + 1)
      · have hc₁ := hc hIn
        simpa only [dataAtLevel, dite_eq_left hc₁] using
          And.intro (hV₀ ⟨_,hc₁⟩) (And.intro (hV ⟨_,hc₁⟩) (hDirect ⟨_,hc₁⟩))
      · have hn : n < S.k := hj
        have hNo : ¬ SequenceIndex.IsLayerBond S (n + 1, levelPoint S (n + 1) x, i) := fun h => hIn (by
          rw [levelPoint_step S hj]
          exact h.2.2.1)
        let z := up (hS S) S.mT S.k n x
        let U₀ := layerConfig S V₀ n
        let U₁ := layerConfig S V n
        have hSize := level_size S hn
        have hBoth := critical_regular_exterior_data_bond_layer S hRM hn x i
          (not_or.mp hIn).1 (not_or.mp hIn).2 hy hNear hNear'
        have hBoxEq : boxR z (loD (hS S)) (hiD (hS S) i i) = twoBlocks z (hS S) i := by
          unfold twoBlocks loD loB hiD hiB
          simp only [or_self]
        have hBox (p : Level[S,n]) (hp : p ∈ boxR z (loD (hS S)) (hiD (hS S) i i)) :
            levelPoint S n p ∈ S.Γ n ∩ W := by
          have hBoxes := twoBlocks_endpoints hSize (hBoxEq ▸ hp)
          refine ⟨hBoth p hBoxes,?_⟩
          rcases hBoxes with hp₀ | hp₁
          · exact retained_support_data_child_on_region S hW hRM hn x hy hNear p hp₀
          · have hRoom : 4*hS S+2 ≤ nn (hS S) S.mT S.k n := by omega
            exact retained_support_data_child_on_region S hW hRM hn (x+unit _ i) hy hNear' p
              (bp_is_next_bm S hn hRoom x i p hp₁)
        have hP := fun j k p (hp : PlaqIn (boxR z (loD (hS S)) (hiD (hS S) i i)) j k p) =>
          critical_regular_layer_data_plaquette_on S V₀ n hε hReg hn.le hBox j k p hp
        obtain ⟨hU₀,hU₁,A,hMove,hA⟩ := retained_background_real_layer_move G V₀ hV₀ B hBL n
        have hUse := hStep U₀ U₁ hU₀ hU₁ (hh ▸ hSize) z i A ε ‖B‖ hε
          (hεr.trans (min_le_left _ _)) (norm_nonneg _) (hB.trans (hεr.trans (min_le_left _ _)))
          (by simpa only [hh] using hP) (fun j p _ => hA j p) (fun j p _ => congrFun (congrFun hMove j) p)
        have hEst : ‖(avgM U₁ z i h : Mat) - (avgM U₀ z i h : Mat)‖ ≤ E * ε := by
          refine hUse.2.2.trans ?_
          calc
            C * (2 * ε + ‖B‖) ≤ C * (2 * ε + ε) :=
              mul_le_mul_of_nonneg_left (by gcongr) hC
            _ = (3 * C) * ε := by ring
            _ ≤ E * ε := mul_le_mul_of_nonneg_right (le_max_right _ _) hε
        simp only [dataAtLevel, dite_eq_right hNo, Mcfg_LogM]
        exact ⟨by simpa only [hh] using hUse.1, by simpa only [hh] using hUse.2.1,
          by simpa only [hh] using hEst⟩
  refine ⟨hV, ?_⟩
  intro j i k x hp hCorners
  obtain ⟨hj,hik,⟨a,b,hin⟩,hOut⟩ := hp
  let y := levelPoint S j (dataCorner S j i k x a b)
  have hDist (u v : Bool) : dist (levelPoint S j (dataCorner S j i k x u v)) y ≤ sp S.L S.k j :=
    dist_dataCorners_le S hj hik x u v a b
  have h00 : levelPoint S j x ∉ S.Ω (j + 1) := by simpa [dataCorner] using hOut false false
  have h10 : levelPoint S j (x + unit _ i) ∉ S.Ω (j + 1) := by simpa [dataCorner] using hOut true false
  have h01 : levelPoint S j (x + unit _ k) ∉ S.Ω (j + 1) := by simpa [dataCorner] using hOut false true
  have h11 : levelPoint S j (x + unit _ i + unit _ k) ∉ S.Ω (j + 1) := by simpa [dataCorner] using hOut true true
  have d00 : dist (levelPoint S j x) y ≤ sp S.L S.k j := by simpa [dataCorner] using hDist false false
  have d10 : dist (levelPoint S j (x + unit _ i)) y ≤ sp S.L S.k j := by simpa [dataCorner] using hDist true false
  have d01 : dist (levelPoint S j (x + unit _ k)) y ≤ sp S.L S.k j := by simpa [dataCorner] using hDist false true
  have d11 : dist (levelPoint S j (x + unit _ i + unit _ k)) y ≤ sp S.L S.k j := by simpa [dataCorner] using hDist true true
  have h₁ := hEdge hj i x h00 h10 hin d00 d10
  have h₂ := hEdge hj k (x + unit _ i) h10 h11 hin d10 d11
  have h₃ := hEdge hj i (x + unit _ k) h01 (by rwa [add_right_comm]) hin d01 (by rwa [add_right_comm])
  have h₄ := hEdge hj k x h00 h01 hin d00 d01
  let A := dataAtLevel S V j
  let U := dataAtLevel S V₀ j
  have hWg : ∀ W ∈ [A i x,A k (x + unit _ i),A i (x + unit _ k),A k x],
      (W : Mat) ∈ Matrix.unitaryGroup (Fin N) ℂ := by
    intro W hW
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hW
    rcases hW with rfl | rfl | rfl | rfl
    all_goals apply G.unitary
    exacts [h₁.2.1, h₂.2.1, h₃.2.1, h₄.2.1]
  have hUg : ∀ W ∈ [U i x,U k (x + unit _ i),U i (x + unit _ k),U k x],
      (W : Mat) ∈ Matrix.unitaryGroup (Fin N) ℂ := by
    intro W hW
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hW
    rcases hW with rfl | rfl | rfl | rfl
    all_goals apply G.unitary
    exacts [h₁.1, h₂.1, h₃.1, h₄.1]
  have hDiff := SupportCont.hs_plaq_sub_le A U i k x hWg hUg
  have hbound := add_le_add (add_le_add (add_le_add
    ((hs_le_opNorm (NeZero.pos N) _).trans h₁.2.2) ((hs_le_opNorm (NeZero.pos N) _).trans h₂.2.2))
      ((hs_le_opNorm (NeZero.pos N) _).trans h₃.2.2)) ((hs_le_opNorm (NeZero.pos N) _).trans h₄.2.2)
  have hReg' := hReg j i k x ⟨hj,hik,⟨a,b,hin⟩,hOut⟩ hCorners
  change hs ((plaq A i k x : Mat) - 1) ≤ C_d' * ε
  rw [show (plaq A i k x : Mat) - 1 =
    ((plaq A i k x : Mat) - (plaq U i k x : Mat)) + ((plaq U i k x : Mat) - 1) by abel]
  exact ((hs_add_le _ _).trans (add_le_add (hDiff.trans hbound) hReg')).trans_eq
    (by unfold C_d'; ring)

/-- The whole-torus application of the same moved-data estimate. -/
theorem retained_background_moved_data_regular (G : GaugeGroup N) (hGc : IsClosed G.mats)
    (L : ℕ) :
    ∃ r C_d' : ℝ, 0 < r ∧ 5 ≤ C_d' ∧
    ∀ (S : SeqDom), S.L = L → 2 * S.L ≤ S.R * S.L ^ S.mM →
    ∀ (V₀ : LBond S → Matˣ) (ε : ℝ), 0 ≤ ε → ε ≤ r → RegularData S V₀ ε →
      (∀ c, V₀ c ∈ G.carrier) →
    ∀ (B : Rows[S]), ‖B‖ ≤ ε → (∀ c, B c ∈ G.lie) →
      (∀ c, retainedBackgroundMovedData V₀ B c ∈ G.carrier) ∧
      RegularData S (retainedBackgroundMovedData V₀ B) (C_d' * ε) := by
  obtain ⟨r,C_d',hr,hC,hOn⟩ := retained_background_moved_data_regular_on G hGc L
  refine ⟨r,C_d',hr,hC,?_⟩
  intro S hSL hRM V₀ ε hε hεr hReg hV₀ B hB hBL
  obtain ⟨hG,hR⟩ := hOn S hSL hRM Set.univ (Or.inl rfl) V₀ ε hε hεr
    ((regularDataOn_univ_iff S V₀ ε).2 hReg) hV₀ B hB hBL
  exact ⟨hG,(regularDataOn_univ_iff S _ _).1 hR⟩

end

end CoreLean.RetainedVariational
