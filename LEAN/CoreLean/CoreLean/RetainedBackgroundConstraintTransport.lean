module

public import CoreLean.RetainedBackgroundFieldStatement
public import CoreLean.RetainedCriticalRegularData
public import CoreLean.RetainedMovedMeanTransport
public import CoreLean.RetainedSupportDataLocality

@[expose] public section

/-! The open mean chart of the actual moved layer data. -/
namespace CoreLean.RetainedVariational

open Lattices SeqDom SequenceAverages SequenceIndex RetainedGauge WalkLocal
  LatticeKappa LatticePaths RelativeAverage MultiscaleAverages BlockPaths
  RetainedInteriorStraddling RetainedCloseTransports RetainedMovedMeanTransport
  RetainedInteriorAveragesStep BlockHolonomies AxialReference NormedSpace AverageHolo RegularAverages
open scoped Matrix.Norms.L2Operator

noncomputable section

variable {N : ℕ} [NeZero N] {S : SeqDom}
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "Rows[" S "]" => (LBond S → Mat)
local notation "Torus[" S "]" => Tor (ellT (SeqDom.L S) (SeqDom.mT S))
local notation "Level[" S ", " j "]" => Site (nn (hS S) (SeqDom.mT S) (SeqDom.k S) j)

/-- A layer input as a form on the corresponding lattice. -/
private def backgroundLayerForm (S : SeqDom) (n : ℕ) (B : Rows[S]) :
    Form1 N (nn (hS S) S.mT S.k n) := by
  classical
  exact fun i x =>
    if h : IsLayerBond S (n, levelPoint S n x, i) then B ⟨_, h⟩ else 0

/-- Each moved datum is analytic in the finite space of all layer rows. -/
theorem retained_background_moved_data_analyticAt (V₀ : LBond S → Matˣ)
    (B : Rows[S]) (b : LBond S) :
    AnalyticAt ℂ (fun D : Rows[S] => (retainedBackgroundMovedData V₀ D b : Mat)) B := by
  have hB := (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : LBond S => Mat) b).analyticAt B
  simp only [retainedBackgroundMovedData, Units.val_mul, expU_val]
  exact ((exp_analytic _).comp_of_eq (hB.fun_const_smul (c := Complex.I)) rfl).fun_mul analyticAt_const

private theorem background_layer_data_analyticAt (V₀ : LBond S → Matˣ)
    (B : Rows[S]) (n : ℕ) (i : Fin 4) (x : Level[S, n]) :
    AnalyticAt ℂ (fun D : Rows[S] => (layerConfig S (retainedBackgroundMovedData V₀ D) n i x : Mat)) B := by
  classical
  by_cases h : IsLayerBond S (n, levelPoint S n x, i)
  · simpa only [layerConfig, dite_eq_left h] using retained_background_moved_data_analyticAt V₀ B ⟨_, h⟩
  · simpa only [layerConfig, dite_eq_right h, Units.val_one] using (analyticAt_const (𝕜 := ℂ) (v := (1 : Mat)) (x := B))

private theorem background_layer_move (V₀ : LBond S → Matˣ) (B : Rows[S]) (n : ℕ) :
    layerConfig S (retainedBackgroundMovedData V₀ B) n =
      moveC (layerConfig S V₀ n) (backgroundLayerForm S n B) := by
  classical
  funext i x
  by_cases h : IsLayerBond S (n, levelPoint S n x, i)
  · simp only [layerConfig, dite_eq_left h, backgroundLayerForm, moveC, retainedBackgroundMovedData]
  · simp only [layerConfig, dite_eq_right h, backgroundLayerForm, moveC, smul_zero, expU_zero, mul_one]

private theorem background_layer_group (G : GaugeGroup N) (V₀ : LBond S → Matˣ)
    (hV₀ : ∀ c, V₀ c ∈ G.carrier) (n : ℕ) : IsGField G (layerConfig S V₀ n) := by
  classical
  intro i x
  unfold layerConfig
  dsimp only
  split_ifs with h
  · exact hV₀ ⟨_, h⟩
  · exact G.carrier.one_mem

private theorem background_layer_form_bound (B : Rows[S]) (n : ℕ) (i : Fin 4) (x : Level[S, n]) :
    ‖backgroundLayerForm S n B i x‖ ≤ ‖B‖ := by
  classical
  unfold backgroundLayerForm
  split_ifs with h
  · exact (pi_norm_le_iff_of_nonneg (norm_nonneg B)).1 le_rfl ⟨_, h⟩
  · rw [norm_zero]
    exact norm_nonneg B

/-- Read the real moved rows as an actual exponential field on the
lower lattice, including the identity fill at unprescribed bonds. -/
theorem retained_background_real_layer_move (G : GaugeGroup N) (V₀ : LBond S → Matˣ)
    (hV₀ : ∀ c, V₀ c ∈ G.carrier) (B : Rows[S]) (hB : ∀ c, B c ∈ G.lie) (n : ℕ) :
    IsGField G (layerConfig S V₀ n) ∧
    IsGField G (layerConfig S (retainedBackgroundMovedData V₀ B) n) ∧
    ∃ A : Form1 N (nn (hS S) S.mT S.k n),
      layerConfig S (retainedBackgroundMovedData V₀ B) n = moveC (layerConfig S V₀ n) A ∧
      ∀ i x, ‖A i x‖ ≤ ‖B‖ := by
  have hVB (c : LBond S) : retainedBackgroundMovedData V₀ B c ∈ G.carrier :=
    G.carrier.mul_mem (exp_mem_of_lie G (hB c)) (hV₀ c)
  exact ⟨background_layer_group G V₀ hV₀ n,
    background_layer_group G (retainedBackgroundMovedData V₀ B) hVB n,
    backgroundLayerForm S n B, background_layer_move V₀ B n, background_layer_form_bound B n⟩

/-- An exterior block read by the constraint belongs to the preceding
prescribed layer and to the wide support. -/
theorem background_exterior_block_layer_on (S : SeqDom) (hRM : 2 * S.L ≤ S.R * S.L ^ S.mM)
    (W : Set (Torus[S])) (hW : S.IsWide W)
    (c : LBond S) (n : ℕ) (hc : c.scale = n + 1)
    (p : Torus[S]) (hp : p = c.val.2.1 ∨ p = S.bend c.scale c.val.2.1 c.val.2.2)
    (hOut : p ∉ S.Ω (n + 1)) :
    let z := up (hS S) S.mT S.k n (crd S (n + 1) p)
    ∀ x ∈ block z (hS S), levelPoint S n x ∈ S.Γ n ∩ W := by
  intro z x hx
  let a := c.val.2.1
  let b := S.bend c.scale a c.val.2.2
  have hTL : a ∈ S.TL c.scale := c.property.2.1
  have hLive : a ∈ S.Ω (n + 1) ∨ b ∈ S.Ω (n + 1) := by
    have hh : a ∈ S.Ω c.scale ∨ a + step S c.scale c.val.2.2 ∈ S.Ω c.scale := c.property.2.2.1
    rw [← SFBounds.bend_eq_step] at hh
    exact hh.imp (fun ha => hc ▸ ha) (fun hb => hc ▸ hb)
  have hn : n < S.k := by
    have hj : c.scale ≤ S.k := c.property.1
    rw [hc] at hj
    exact hj
  have hLocal : Bm z (hS S) x := by
    obtain ⟨v, hv, hvx⟩ := hx
    exact hvx ▸ bm_ofs (by have := level_size S hn; omega) hv
  have hLocalW (hpTL : p ∈ S.TL (n+1)) {q : Torus[S]} (hq : q ∈ S.Ω (n+1))
      (hNear : dist p q ≤ sp S.L S.k (n+1)) : levelPoint S n x ∈ W := by
    apply retained_support_data_child_on_region S hW hRM hn (crd S (n+1) p) hq ?_ x hLocal
    have he : levelPoint S (n+1) (crd S (n+1) p) = p :=
      levelPoint_crd S (j := n+1) (Nat.succ_le_of_lt hn) hpTL
    rw [he]
    exact hNear
  rcases hp with hp | hp
  · have hpTL : p ∈ S.TL (n + 1) := (hp.symm ▸ (hc ▸ hTL))
    have hIn : b ∈ S.Ω (n + 1) := hLive.resolve_left (by simpa only [hp, a] using hOut)
    have hNear : dist p b ≤ sp S.L S.k (n + 1) := by
      rw [hp]
      exact hc ▸ S.dist_bend c.scale a c.val.2.2
    exact ⟨constraintExterior_child_layer S hRM hn hpTL hOut hIn hNear x hLocal,hLocalW hpTL hIn hNear⟩
  · have hpTL : p ∈ S.TL (n + 1) := hp.symm ▸ (hc ▸ S.bend_mem hTL c.val.2.2)
    have hIn : a ∈ S.Ω (n + 1) := hLive.resolve_right (by simpa only [hp, b, a] using hOut)
    have hNear : dist p a ≤ sp S.L S.k (n + 1) := by
      rw [hp, dist_comm]
      exact hc ▸ S.dist_bend c.scale a c.val.2.2
    exact ⟨constraintExterior_child_layer S hRM hn hpTL hOut hIn hNear x hLocal,hLocalW hpTL hIn hNear⟩

/-- An exterior block read by the constraint belongs to the preceding
prescribed layer, by the original layer separation. -/
theorem background_exterior_block_layer (S : SeqDom) (hRM : 2 * S.L ≤ S.R * S.L ^ S.mM)
    (c : LBond S) (n : ℕ) (hc : c.scale = n + 1)
    (p : Torus[S]) (hp : p = c.val.2.1 ∨ p = S.bend c.scale c.val.2.1 c.val.2.2)
    (hOut : p ∉ S.Ω (n + 1)) :
    let z := up (hS S) S.mT S.k n (crd S (n + 1) p)
    ∀ x ∈ block z (hS S), levelPoint S n x ∈ S.Γ n :=
  fun x hx => (background_exterior_block_layer_on S hRM Set.univ (Or.inl rfl) c n hc p hp hOut x hx).1

/-- The complex moved mean on every exterior block has the actual open
chart and a uniform transport-ratio bound on a wide support. -/
theorem retained_background_exterior_transport_on (G : GaugeGroup N)
    (L : ℕ) (hL₀ : 3 ≤ L) :
    ∃ ε₀ r : ℝ, 0 < ε₀ ∧ 0 < r ∧
    ∀ (S : SeqDom), S.L = L → 2 * S.L ≤ S.R * S.L ^ S.mM →
    ∀ (W : Set (Torus[S])), S.IsWide W →
    ∀ (V₀ : LBond S → Matˣ) (ε : ℝ), 0 ≤ ε → ε ≤ ε₀ →
      RegularDataOn S W V₀ ε → (∀ c, V₀ c ∈ G.carrier) →
    ∀ (B : Rows[S]), ‖B‖ ≤ r → ∀ (c : LBond S) n, c.scale = n + 1 → ∀ p : Torus[S],
      (p = c.val.2.1 ∨ p = S.bend c.scale c.val.2.1 c.val.2.2) → p ∉ S.Ω (n + 1) →
      let z := up (hS S) S.mT S.k n (crd S (n + 1) p)
      ∀ x : Pts (hS S),
        let Q := trans (layerConfig S (retainedBackgroundMovedData V₀ B) n) z (hS S) x *
          (trans (layerConfig S V₀ n) z (hS S) x)⁻¹
        ‖(Q : Mat) - 1‖ ≤ 192 * (L : ℝ) * ‖B‖ ∧
        AnalyticAt ℂ (fun D : Rows[S] =>
          ((trans (layerConfig S (retainedBackgroundMovedData V₀ D) n) z (hS S) x *
            (trans (layerConfig S V₀ n) z (hS S) x)⁻¹ : Matˣ) : Mat)) B := by
  let ℓ : ℝ := L
  have hℓ : 0 < ℓ := by dsimp only [ℓ]; exact_mod_cast (show 0 < L from by omega)
  have hN : 0 < Real.sqrt (N : ℝ) := Real.sqrt_pos.2 (by exact_mod_cast NeZero.pos N)
  let ε₀ := (1 / 131072 : ℝ) / (6 * ℓ^2 * Real.sqrt N)
  let r := (1 / 4096 : ℝ) / (2^9 * ℓ)
  refine ⟨ε₀, r, by unfold ε₀; positivity, by unfold r; positivity, ?_⟩
  intro S hSL hRM W hW V₀ ε hε hε₀ hData hV₀ B hB c n hc p hp hOut z x Q
  have hn : n < S.k := by
    have hj : c.scale ≤ S.k := c.property.1
    rw [hc] at hj
    exact hj
  have hSize : 4 * hS S + 2 ≤ nn (hS S) S.mT S.k n := by have := level_size S hn; omega
  have hCoeff : ((2 * hS S + 1 : ℕ) : ℝ) = ℓ := by rw [← L_eq S, hSL]
  have hh : ((hS S : ℕ) : ℝ) ≤ ℓ := by
    have he : 2 * hS S + 1 = L := (L_eq S).symm.trans hSL
    dsimp only [ℓ]
    exact_mod_cast (show hS S ≤ L from by omega)
  let β := Real.sqrt N * ε
  have hβ : 0 ≤ β := mul_nonneg hN.le hε
  have hβ₀ : 6 * (hS S : ℝ)^2 * β ≤ 1 / 131072 := by
    have h := (le_div_iff₀ (by positivity : 0 < 6 * ℓ^2 * Real.sqrt N)).1 hε₀
    apply (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (Nat.cast_nonneg _) hh 2) (by norm_num : (0 : ℝ) ≤ 6)) hβ).trans
    convert h using 1
    unfold β
    ring
  have hB₀ : (2 : ℝ)^9 * ((2 * hS S + 1 : ℕ) : ℝ) * ‖B‖ ≤ 1 / 4096 := by
    rw [hCoeff, mul_comm]
    exact (le_div_iff₀ (by positivity : 0 < (2 : ℝ)^9 * ℓ)).1 hB
  have hP : PlaqBound (layerConfig S V₀ n) (block z (hS S)) β := by
    intro i k y _ hP
    have hLocal := background_exterior_block_layer_on S hRM W hW c n hc p hp hOut
    have hP' := critical_regular_layer_data_plaquette_on S V₀ n hε hData hn.le hLocal i k y hP
    exact (opNorm_le_sqrt_mul_hs _).trans (mul_le_mul_of_nonneg_left hP' hN.le)
  obtain ⟨⟨A, hA, hAn⟩, hLog, hExps⟩ :=
    retained_moved_mean_transport G (layerConfig S V₀ n) (background_layer_group G V₀ hV₀ n)
      z (hS S) hSize (backgroundLayerForm S n B) hβ (norm_nonneg _) hβ₀ hB₀ hP
      (fun i y _ _ => background_layer_form_bound B n i y) x
  have hMove := background_layer_move V₀ B n
  have hQ : Q = expU (Complex.I • A) := by
    dsimp only [Q]
    rwa [hMove]
  have hAn' : ‖A‖ ≤ 96 * ℓ * ‖B‖ := by rwa [hCoeff] at hAn
  have hB₁ : (2 : ℝ)^9 * ℓ * ‖B‖ ≤ 1 / 4096 := hCoeff ▸ hB₀
  have hA₁ : ‖A‖ ≤ 1 := by nlinarith only [hAn', hB₁]
  refine ⟨?_, ?_⟩
  · rw [hQ, expU_val]
    refine (BakerCampbellHausdorff.norm_exp_sub_one_le ℂ _).trans ?_
    rw [norm_smul, Complex.norm_I, one_mul]
    exact (exp_sub_one_le_two_mul' (norm_nonneg A) hA₁).trans (by linarith only [hAn'])
  · have hT := trans_analyticAt (fun D => layerConfig S (retainedBackgroundMovedData V₀ D) n)
        (background_layer_data_analyticAt V₀ B n) z (hS S) x
      (by rwa [hMove]) (by rw [hMove]; exact hExps.trans (by norm_num))
    simpa only [Units.val_mul] using hT.fun_mul
      (analyticAt_const (𝕜 := ℂ) (v := (((trans (layerConfig S V₀ n) z (hS S) x)⁻¹ : Matˣ) : Mat)) (x := B))

/-- The open moved-data chart on the whole torus. -/
theorem retained_background_exterior_transport (G : GaugeGroup N)
    (L : ℕ) (hL₀ : 3 ≤ L) :
    ∃ ε₀ r : ℝ, 0 < ε₀ ∧ 0 < r ∧
    ∀ (S : SeqDom), S.L = L → 2 * S.L ≤ S.R * S.L ^ S.mM →
    ∀ (V₀ : LBond S → Matˣ) (ε : ℝ), 0 ≤ ε → ε ≤ ε₀ →
      RegularData S V₀ ε → (∀ c, V₀ c ∈ G.carrier) →
    ∀ (B : Rows[S]), ‖B‖ ≤ r → ∀ (c : LBond S) n, c.scale = n + 1 → ∀ p : Torus[S],
      (p = c.val.2.1 ∨ p = S.bend c.scale c.val.2.1 c.val.2.2) → p ∉ S.Ω (n + 1) →
      let z := up (hS S) S.mT S.k n (crd S (n + 1) p)
      ∀ x : Pts (hS S),
        let Q := trans (layerConfig S (retainedBackgroundMovedData V₀ B) n) z (hS S) x *
          (trans (layerConfig S V₀ n) z (hS S) x)⁻¹
        ‖(Q : Mat) - 1‖ ≤ 192 * (L : ℝ) * ‖B‖ ∧
        AnalyticAt ℂ (fun D : Rows[S] =>
          ((trans (layerConfig S (retainedBackgroundMovedData V₀ D) n) z (hS S) x *
            (trans (layerConfig S V₀ n) z (hS S) x)⁻¹ : Matˣ) : Mat)) B := by
  obtain ⟨ε₀,r,hε₀,hr,hOn⟩ := retained_background_exterior_transport_on G L hL₀
  exact ⟨ε₀,r,hε₀,hr,fun S hSL hRM V₀ ε hε hεr hReg hV₀ =>
    hOn S hSL hRM Set.univ (Or.inl rfl) V₀ ε hε hεr ((regularDataOn_univ_iff S V₀ ε).2 hReg) hV₀⟩

end

end CoreLean.RetainedVariational
