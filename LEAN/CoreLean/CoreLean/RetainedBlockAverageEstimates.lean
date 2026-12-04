import CoreLean.RetainedBlockAverageLocality

/-! Quantitative bounds for the transports of the block averages. -/

namespace CoreLean.RelativeAverage

open AxialReference AxialStraightLattice BoxGeometry LatticePaths LatticeKappa BlockPaths
  RegularAverages MultiscaleAverages AverageHolo SFBounds
open scoped Matrix.Norms.L2Operator

noncomputable section

variable {N : ℕ} [NeZero N]
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => Matˣ
local notation "logM" => fun W : GLN => LogM (W : Mat)

set_option maxHeartbeats 2200000 in
-- The inductive bound tracks the same factor for the product, its inverse and the difference.
/-- Quantitative composition of the near-isometries along the block chain. -/
private theorem WB_pair_estimates (G : GaugeGroup N) (h nl : ℕ)
    (nn : ℕ → ℕ) [∀ l, NeZero (nn l)] (base : ∀ l, Site (nn l))
    (V U : ∀ l, Config N (nn l)) (ε : ℕ → ℝ)
    (hε : ∀ l < nl, 0 ≤ ε l ∧ ε l ≤ 1 / 2)
    (hStep : ∀ l < nl, ∀ y, Lat (Lz h) (l + 1) y → Rg h nl 0 (l + 1) y →
      ∀ p : Pts h,
        trans (U l) (img h (base l) l y) h p ∈ G.carrier ∧
        ∀ Z : Mat, ‖Ad (trans (V l) (img h (base l) l y) h p) Z -
          Ad (trans (U l) (img h (base l) l y) h p) Z‖ ≤ ε l * ‖Z‖) :
    ∀ l ≤ nl, ∀ y, Lat (Lz h) l y → Rg h nl 0 l y → ∀ p : Fin l → Pts h,
      let S := ∑ k ∈ Finset.range l, ε k
      let W := WB h nn base V l y p
      let W₀ := WB h nn base U l y p
      W₀ ∈ G.carrier ∧ ∀ Z : Mat,
        ‖Ad W Z‖ ≤ Real.exp (2 * S) * ‖Z‖ ∧
        ‖Ad W⁻¹ Z‖ ≤ Real.exp (2 * S) * ‖Z‖ ∧
        ‖Ad W Z - Ad W₀ Z‖ ≤ Real.exp (2 * S) * S * ‖Z‖ := by
  intro l
  induction l with
  | zero =>
    intro _ y _ _ p S W W₀
    refine ⟨G.carrier.one_mem, fun Z => ?_⟩
    simp [W, W₀, S, WB, Ad]
  | succ l ih =>
    intro hl y hy hR p S W W₀
    have hlt : l < nl := by omega
    let y' := y + Lz h ^ l • offP h (p 0)
    let v := trans (V l) (img h (base l) l y) h (p 0)
    let u := trans (U l) (img h (base l) l y) h (p 0)
    let w := WB h nn base V l y' (Fin.tail p)
    let w₀ := WB h nn base U l y' (Fin.tail p)
    let s := ∑ k ∈ Finset.range l, ε k
    obtain ⟨hu, hNear⟩ := hStep l hlt y hy hR (p 0)
    obtain ⟨hw₀, hPrev⟩ := ih hlt.le y' (lat_add_smul (lat_succ_le hy) _) (rg_site hR (p 0)) (Fin.tail p)
    have stepIso (Z : Mat) : ‖Ad u Z‖ = ‖Z‖ := SupportCont.opNorm_Ad_unitary (G.unitary u hu) Z
    have prevIso (Z : Mat) : ‖Ad w₀ Z‖ = ‖Z‖ := SupportCont.opNorm_Ad_unitary (G.unitary w₀ hw₀) Z
    have hV := BlockAverageTransports.near_iso (hε l hlt).1 (hε l hlt).2 stepIso hNear
    have hs : 0 ≤ s := Finset.sum_nonneg fun k hk => (hε k ((Finset.mem_range.1 hk).trans hlt)).1
    have hS : S = s + ε l := Finset.sum_range_succ ε l
    have hFactor : Real.exp (2 * S) = Real.exp (2 * s) * Real.exp (2 * ε l) := by
      rw [hS, mul_add, Real.exp_add]
    have hFactorOne : 1 ≤ Real.exp (2 * S) := by
      rw [hS]
      exact Real.one_le_exp (by linarith [(hε l hlt).1])
    change u * w₀ ∈ G.carrier ∧ _
    refine ⟨G.carrier.mul_mem hu hw₀, fun Z => ?_⟩
    change ‖Ad (v * w) Z‖ ≤ _ ∧ ‖Ad (v * w)⁻¹ Z‖ ≤ _ ∧ ‖Ad (v * w) Z - Ad (u * w₀) Z‖ ≤ _
    simp only [_root_.mul_inv_rev, Ad_mul]
    refine ⟨?_, ?_, ?_⟩
    · rw [hFactor]
      calc
        _ ≤ Real.exp (2 * ε l) * ‖Ad w Z‖ := (hV _).1
        _ ≤ Real.exp (2 * ε l) * (Real.exp (2 * s) * ‖Z‖) := by
          exact mul_le_mul_of_nonneg_left (hPrev Z).1 (Real.exp_pos _).le
        _ = _ := by ring
    · rw [hFactor]
      calc
        _ ≤ Real.exp (2 * s) * ‖Ad v⁻¹ Z‖ := (hPrev (Ad v⁻¹ Z)).2.1
        _ ≤ Real.exp (2 * s) * (Real.exp (2 * ε l) * ‖Z‖) := by
          exact mul_le_mul_of_nonneg_left (hV Z).2 (Real.exp_pos _).le
        _ = _ := by ring
    · have hD : Ad v (Ad w Z) - Ad u (Ad w₀ Z) =
          Ad v (Ad w Z - Ad w₀ Z) + (Ad v (Ad w₀ Z) - Ad u (Ad w₀ Z)) := by
        rw [Ad_sub]
        abel
      rw [hD]
      calc
        _ ≤ ‖Ad v (Ad w Z - Ad w₀ Z)‖ + ‖Ad v (Ad w₀ Z) - Ad u (Ad w₀ Z)‖ := norm_add_le _ _
        _ ≤ Real.exp (2 * ε l) * ‖Ad w Z - Ad w₀ Z‖ + ε l * ‖Z‖ := by
          exact add_le_add (hV _).1 (by simpa only [prevIso] using hNear (Ad w₀ Z))
        _ ≤ Real.exp (2 * ε l) * (Real.exp (2 * s) * s * ‖Z‖) + ε l * ‖Z‖ := by
          gcongr
          exact (hPrev Z).2.2
        _ = Real.exp (2 * S) * s * ‖Z‖ + ε l * ‖Z‖ := by rw [hFactor]; ring
        _ ≤ Real.exp (2 * S) * s * ‖Z‖ + Real.exp (2 * S) * ε l * ‖Z‖ := by
          have h := mul_le_mul_of_nonneg_right hFactorOne
            (mul_nonneg (hε l hlt).1 (norm_nonneg Z))
          exact add_le_add le_rfl (by simpa only [one_mul, ← mul_assoc] using h)
        _ = _ := by rw [hS]; ring

set_option maxRecDepth 4096 in
set_option maxHeartbeats 8000000 in
-- Supply the regularity estimates for the actual level families and the chain of their transports.
/-- The common transport estimates for the complex average and the gauge-group reference. -/
theorem twoBlockAverageTransportEstimates (G : GaugeGroup N) (hGc : IsClosed G.mats)
    (hconn : IsConnected (G.carrier : Set GLN)) (h : ℕ) (hh : 1 ≤ h) :
    TwoBlockAverageTransportEstimates G h := by
  classical
  obtain ⟨cP, hcP, hPlaq⟩ := plaq_levels G hGc (NeZero.pos N)
  obtain ⟨cF, CF, Cfl, hcF, hCF, hCfl, hFluct⟩ := fluct_lieC_from_data G hGc h hh
  obtain ⟨cG, CG, hcG, hCG, hGroup⟩ := block_transports_mem_Gc_from_data G hGc h hh
  obtain ⟨cT, CT, hcT, hCT, hNear⟩ := trans_near_iso (N := N) h 0
  obtain ⟨cU, hcU, hReal⟩ := trans_mem_G G hGc h 0
  choose cA hcA hAeq using fun i : Fin 4 => avgM_eq_avgB G hGc h i
  let cE := Finset.univ.inf' Finset.univ_nonempty cA
  have hcE : 0 < cE := (Finset.lt_inf'_iff _).2 fun i _ => hcA i
  have hcEA (i : Fin 4) : cE ≤ cA i := Finset.inf'_le _ (Finset.mem_univ i)
  let L : ℝ := ((2 * h + 1 : ℕ) : ℝ)
  have hL₃ : 3 ≤ L := by
    have : (1 : ℝ) ≤ h := by exact_mod_cast hh
    dsimp only [L]
    push_cast
    linarith
  have hLone : 1 ≤ L := by linarith
  have hL : 0 < L := by linarith
  let C₃ := 2 * (4 * Cfl + 4)
  have hC₃ : 0 < C₃ := by dsimp only [C₃]; positivity
  let cap := min cP (min (cE / 2) (min (cF / 2) (cG / 2)))
  let stepCap := min (cU / 2) (min (cT / (2 + C₃))
    (min (1 / (6 * (CF + CG + 1))) (Real.log 2 / (2 * (CT * C₃ + 1)))))
  let c := min cap stepCap
  have hLog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hc : 0 < c := by
    dsimp only [c, cap, stepCap]
    exact lt_min (lt_min hcP (lt_min (by positivity) (lt_min (by positivity) (by positivity))))
      (lt_min (by positivity) (lt_min (by positivity) (lt_min (by positivity) (by positivity))))
  have hCap : c ≤ cap := min_le_left _ _
  have hStepCap : c ≤ stepCap := min_le_right _ _
  have hcP' : c ≤ cP := hCap.trans (min_le_left _ _)
  have hcE' : c ≤ cE / 2 := hCap.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hcF' : c ≤ cF / 2 :=
    hCap.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hcG' : c ≤ cG / 2 :=
    hCap.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
  have hcU' : c ≤ cU / 2 := hStepCap.trans (min_le_left _ _)
  have hcT' : c ≤ cT / (2 + C₃) := hStepCap.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hcSmall : c ≤ 1 / (6 * (CF + CG + 1)) :=
    hStepCap.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hcLog : c ≤ Real.log 2 / (2 * (CT * C₃ + 1)) :=
    hStepCap.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
  have hScaledT : (2 + C₃) * c ≤ cT := by
    have hh := (le_div_iff₀ (show 0 < 2 + C₃ by positivity)).1 hcT'
    linarith only [hh]
  have hScaledSmall : 6 * (CF + CG + 1) * c ≤ 1 := by
    have hh := (le_div_iff₀ (show 0 < 6 * (CF + CG + 1) by positivity)).1 hcSmall
    linarith only [hh]
  have hScaledLog : 2 * (CT * C₃ + 1) * c ≤ Real.log 2 := by
    have hh := (le_div_iff₀ (show 0 < 2 * (CT * C₃ + 1) by positivity)).1 hcLog
    linarith only [hh]
  have hPositive (m k n : ℕ) (hn : n ≤ k) (hSize : ∀ l, 4 * h + 4 ≤ nn h m k l)
      (c₀ : Fin 4 → ℤ) (U : Config N (nn h m k 0)) (hU : IsGField G U)
      (A : Form1 N (nn h m k 0)) {α₀ α₁ : ℝ}
      (hα₀ : 0 ≤ α₀) (hα₀c : α₀ ≤ c) (hα₁ : 0 < α₁) (hα₁c : α₁ ≤ c)
      (hA : ∀ i x, A i x ∈ G.lieC ∧ ‖A i x‖ ≤ α₁ / L ^ n)
      (hP : ∀ i j x, Rg h n 0 0 x → Rg h n 0 0 (x + Pi.single i 1) →
        Rg h n 0 0 (x + Pi.single j 1) → Rg h n 0 0 (x + Pi.single i 1 + Pi.single j 1) →
        hs (((plaq U i j (ofs (LevelsBridge.baseOf h m k c₀ n 0) x) : GLN) : Mat) - 1) ≤
          α₀ / (L ^ n)^2) :
      RetainedBlockAverageTransportClaims G h m k n c₀ U A CT C₃ α₁ := by
    let b := LevelsBridge.baseOf h m k c₀ n
    let Wf (a : Form1 N (nn h m k 0)) := Mpow h m k (fun _ => True) logM (moveC U a)
    let U₀ := VBchain h m k G U
    let K := (L^2)⁻¹
    let a₀ (l : ℕ) := 2 * (α₀ * K ^ (n - l))
    let a₁ (l : ℕ) := C₃ * α₁ * (L ^ (n - l))⁻¹
    have hKpow (l : ℕ) : K ^ l ≤ (L ^ l)⁻¹ := by
      rw [show K ^ l = ((L ^ l)^2)⁻¹ by simp [K, inv_pow, ← pow_mul, Nat.mul_comm]]
      exact inv_anti₀ (by positivity) (le_self_pow₀ (one_le_pow₀ hLone) (by decide))
    have hKone (l : ℕ) : K ^ l ≤ 1 :=
      (hKpow l).trans (inv_le_one_of_one_le₀ (one_le_pow₀ hLone))
    have h0_le (l : ℕ) : a₀ l ≤ 2 * α₀ := by
      exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_right hα₀ (hKone _)) (by norm_num)
    have h1_le (l : ℕ) : a₁ l ≤ C₃ * α₁ :=
      mul_le_of_le_one_right (by positivity) (inv_le_one_of_one_le₀ (one_le_pow₀ hLone))
    have hU₀ := VBchain_mem h m k G hGc U hU
    have hUp (l : ℕ) (hl : l < n) (x : Fin 4 → ℤ) (hx : Lat (Lz h) (l + 1) x) :
        up h m k l (img h (b (l + 1)) (l + 1) x) = img h (b l) l x :=
      LevelsBridge.up_img h m k b l (hl.trans_le hn) (LevelsBridge.base_up h m k c₀ n l hl (hl.trans_le hn)) x hx
    have hP₀ (i j x) (_ : Lat (Lz h) 0 x) (hx : Rg h n 0 0 x)
        (hi : Rg h n 0 0 (x + Pi.single i 1)) (hj : Rg h n 0 0 (x + Pi.single j 1))
        (hij : Rg h n 0 0 (x + Pi.single i 1 + Pi.single j 1)) :
        hs (((plaq (U₀ 0) i j (img h (b 0) 0 x) : GLN) : Mat) - 1) ≤ α₀ * K ^ n := by
      have he : img h (b 0) 0 x = ofs (b 0) x :=
        congrArg (ofs (b 0)) (funext fun j => by simp [qt])
      rw [he]
      exact (hP i j x hx hi hj hij).trans_eq (by simp [K, inv_pow, ← pow_mul, Nat.mul_comm, div_eq_mul_inv])
    have hPL (l : ℕ) (hl : l ≤ n) (i j : Fin 4) (hij : i ≠ j) (x : Fin 4 → ℤ)
        (hx : Lat (Lz h) l x) (h₀ : Rg h n 0 l x)
        (hi : Rg h n 0 l (x + Lz h ^ l • Pi.single i 1))
        (hj : Rg h n 0 l (x + Lz h ^ l • Pi.single j 1)) :
        hs (((plaq (U₀ l) i j (img h (b l) l x) : GLN) : Mat) - 1) ≤ a₀ l :=
      hPlaq h hh n 0 (nn h m k) hSize b U₀ (fun l _ => hU₀ l) (offP h) (ordG h)
        (by simp [Pts]) (fun p => card_ords_pos (offP h p)) (offP_inM h) (ordG_perm h)
        α₀ hα₀ (hα₀c.trans hcP') hP₀ l hl
        (fun s hs i z hz _ _ => by
          change avgB G (U₀ s) (up h m k s (img h (b (s + 1)) (s + 1) z)) i (2 * h + 1)
            (offP h) (ordG h) = _
          rw [hUp s (hs.trans_le hl) z hz])
        i j hij x hx h₀ hi hj
    have hBox (l : ℕ) (hl : l < n) (i : Fin 4) (x : Fin 4 → ℤ) (hx : Lat (Lz h) (l + 1) x)
        (h₀ : Rg h n 0 (l + 1) x) (h₁ : Rg h n 0 (l + 1) (x + Lz h ^ (l + 1) • Pi.single i 1)) :
        ∀ j k z, PlaqIn (boxR (img h (b l) l x) (loD h) (hiD h i i)) j k z →
          hs (((plaq (U₀ l) j k z : GLN) : Mat) - 1) ≤ a₀ l := by
      intro j k z hz
      by_cases he : j = k
      · subst k
        rw [plaq_self, Units.val_one, sub_self, hs_zero']
        dsimp only [a₀, K]
        positivity
      · obtain ⟨x', hx', hR, hRi, hRj, rfl⟩ := box_plaq (hSize l) (b l) hx h₀ h₁ hz
        exact hPL l hl.le j k he x' hx' hR hRi hRj
    have hDat (l : ℕ) (hl : l < n) (i : Fin 4) (x : Fin 4 → ℤ) (hx : Lat (Lz h) (l + 1) x)
        (h₀ : Rg h n 0 (l + 1) x) (h₁ : Rg h n 0 (l + 1) (x + Lz h ^ (l + 1) • Pi.single i 1)) :
        (∀ j k z, PlaqIn (boxR (img h (b l) l x) (loD h) (hiD h i i)) j k z →
          hs (((plaq (U₀ l) j k z : GLN) : Mat) - 1) ≤ a₀ l) ∧
        U₀ (l + 1) i (img h (b (l + 1)) (l + 1) x) = avgM (U₀ l) (img h (b l) l x) i h ∧
        ∀ a : Form1 N (nn h m k 0),
          Wf a (l + 1) i (img h (b (l + 1)) (l + 1) x) = avgM (Wf a l) (img h (b l) l x) i h ∧
          BchainV h m k U₀ a (l + 1) i (img h (b (l + 1)) (l + 1) x) =
            relLog (U₀ l) (BchainV h m k U₀ a l) (img h (b l) l x) i h := by
      refine ⟨hBox l hl i x hx h₀ h₁, ?_, fun a => ⟨?_, ?_⟩⟩
      · change avgB G (U₀ l) (up h m k l (img h (b (l + 1)) (l + 1) x)) i (2 * h + 1)
          (offP h) (ordG h) = _
        rw [hUp l hl x hx]
        have hSmall : a₀ l ≤ cA i := (h0_le l).trans (by linarith [hα₀c.trans hcE', hcEA i])
        exact (hAeq i (U₀ l) (hU₀ l) (hSize l) (img h (b l) l x) (a₀ l)
          (by dsimp only [a₀, K]; positivity) hSmall (hBox l hl i x hx h₀ h₁)).symm
      · exact LevelsBridge.mpow_level h m k _ c₀ n l hl (hl.trans_le hn) i x hx
      · change relLog (U₀ l) (BchainV h m k U₀ a l) (up h m k l (img h (b (l + 1)) (l + 1) x)) i h = _
        rw [hUp l hl x hx]
    have hGauge (l : ℕ) (hl : l < n) (x : Fin 4 → ℤ) (hx : Lat (Lz h) (l + 1) x)
        (_ : Rg h n 0 (l + 1) x) (a : Form1 N (nn h m k 0)) :
        gchainV h m k U₀ a (l + 1) (img h (b (l + 1)) (l + 1) x) =
          gchainV h m k U₀ a l (img h (b l) l x) *
            siteFactor (U₀ l) (BchainV h m k U₀ a l) (img h (b l) l x) h := by
      simp only [gchainV, hUp l hl x hx]
    have hInput (a : Form1 N (nn h m k 0)) (i : Fin 4) (x : Fin 4 → ℤ)
        (_ : Lat (Lz h) 0 x) (_ : Rg h n 0 0 x) (_ : Rg h n 0 0 (x + Lz h ^ 0 • Pi.single i 1)) :
        Wf a 0 i (img h (b 0) 0 x) = moveC (U₀ 0) (BchainV h m k U₀ a 0) i (img h (b 0) 0 x) ∧
          BchainV h m k U₀ a 0 i (img h (b 0) 0 x) = a i (img h (b 0) 0 x) := ⟨rfl,rfl⟩
    have hDecay (l : ℕ) (_ : l < n) : 0 ≤ a₀ l ∧ a₀ l ≤ (2 * α₀) * (L ^ (n - l))⁻¹ := by
      refine ⟨by dsimp only [a₀, K]; positivity, ?_⟩
      simpa only [a₀, mul_assoc] using mul_le_mul_of_nonneg_left (hKpow (n - l)) (show 0 ≤ 2 * α₀ by positivity)
    have hNorm : ‖A‖ < (2 * α₁) * (L^n)⁻¹ := by
      have hBound : ‖A‖ ≤ α₁ / L ^ n :=
        (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i =>
          (pi_norm_le_iff_of_nonneg (by positivity)).2 fun x => (hA i x).2
      rw [div_eq_mul_inv] at hBound
      exact hBound.trans_lt (mul_lt_mul_of_pos_right (by linarith) (by positivity))
    have hBudget : (CF + CG + 1) * (2 * α₀ + 2 * (2 * α₁)) ≤ 1 := by
      have hA := mul_le_mul_of_nonneg_left (show 2 * α₀ + 2 * (2 * α₁) ≤ 6 * c by linarith)
        (show 0 ≤ CF + CG + 1 by positivity)
      nlinarith only [hA, hScaledSmall]
    have hBudgetF : CF * (2 * α₀ + 2 * (2 * α₁)) ≤ 1 :=
      (mul_le_mul_of_nonneg_right (show CF ≤ CF + CG + 1 by linarith) (by positivity)).trans hBudget
    have hBudgetG : CG * (2 * α₀ + 2 * (2 * α₁)) ≤ 1 :=
      (mul_le_mul_of_nonneg_right (show CG ≤ CF + CG + 1 by linarith) (by positivity)).trans hBudget
    have hΦ := hFluct n 0 (nn h m k) hSize b U₀ (BchainV h m k U₀) (gchainV h m k U₀) Wf a₀
      (2 * α₁) (2 * α₀) hU₀ hDat hGauge (fun _ _ => rfl) hInput hDecay
      (by positivity) (by positivity) (by linarith [hα₀c.trans hcF']) (by linarith [hα₁c.trans hcF'])
      hBudgetF
    let V := Wf A
    have hLocalLog (l : ℕ) (hl : l ≤ n) (i : Fin 4) (x : Fin 4 → ℤ)
        (hx : Lat (Lz h) l x) (h₀ : Rg h n 0 l x)
        (h₁ : Rg h n 0 l (x + Lz h ^ l • Pi.single i 1)) :
        ∃ B ∈ G.lieC, V l i (img h (b l) l x) = expU (Complex.I • B) * U₀ l i (img h (b l) l x) ∧
          ‖B‖ ≤ a₁ l := by
      obtain ⟨B, hB, hEq, hb⟩ := hΦ l hl i x hx h₀ h₁ A (fun i x => (hA i x).1) hNorm
      exact ⟨B, hB, hEq, hb.trans_eq (by dsimp only [C₃, a₁, L]; ring)⟩
    let B (l : ℕ) (i : Fin 4) (z : Site (nn h m k l)) : Mat :=
      if hB : ∃ Y ∈ G.lieC, V l i z = expU (Complex.I • Y) * U₀ l i z ∧ ‖Y‖ ≤ a₁ l
      then hB.choose else 0
    have hB (l : ℕ) (hl : l ≤ n) (i : Fin 4) (x : Fin 4 → ℤ)
        (hx : Lat (Lz h) l x) (h₀ : Rg h n 0 l x)
        (h₁ : Rg h n 0 l (x + Lz h ^ l • Pi.single i 1)) :
        V l i (img h (b l) l x) = moveC (U₀ l) (B l) i (img h (b l) l x) ∧
          ‖B l i (img h (b l) l x)‖ ≤ a₁ l := by
      have he := hLocalLog l hl i x hx h₀ h₁
      simp only [moveC, B, dif_pos he]
      exact he.choose_spec.2
    let ε (l : ℕ) := CT * a₁ l
    have hSum : ∑ l ∈ Finset.range n, ε l ≤ CT * C₃ * α₁ / 2 := by
      have hh := mul_le_mul_of_nonneg_left (BlockAverageTransports.sum_inv_pow_le L hL₃ n)
        (show 0 ≤ CT * C₃ * α₁ by positivity)
      simpa only [ε, a₁, ← mul_assoc, Finset.mul_sum, div_eq_mul_inv, one_div, mul_one] using hh
    have hε0 (l : ℕ) : 0 ≤ ε l := by dsimp only [ε, a₁]; positivity
    have hε (l : ℕ) (hl : l < n) : 0 ≤ ε l ∧ ε l ≤ 1 / 2 := by
      refine ⟨hε0 l, ?_⟩
      have hElem := Finset.single_le_sum (s := Finset.range n) (fun i _ => hε0 i) (Finset.mem_range.2 hl)
      have hL2 := Real.log_two_lt_d9
      have hC := mul_le_mul_of_nonneg_left hα₁c (show 0 ≤ CT * C₃ by positivity)
      nlinarith only [hElem, hSum, hScaledLog, hL2, hC, hc]
    have hStep (l : ℕ) (hl : l < n) (y : Fin 4 → ℤ) (hy : Lat (Lz h) (l + 1) y)
        (hyR : Rg h n 0 (l + 1) y) (p : Pts h) :
        trans (U₀ l) (img h (b l) l y) h p ∈ G.carrier ∧
        ∀ Z : Mat, ‖Ad (trans (V l) (img h (b l) l y) h p) Z -
          Ad (trans (U₀ l) (img h (b l) l y) h p) Z‖ ≤ ε l * ‖Z‖ := by
      obtain ⟨x, s, hx, hx₀, hx₁, hyEq⟩ := rg_end_img (b l) (by omega : l + 1 ≤ n) hy hyR
      have hPt := hBox l hl 0 x hx hx₀ hx₁
      have hBnd (i : Fin 4) (z : Site (nn h m k l)) (hz : BoxBond (img h (b l) l x) h 0 i z) :
          ‖B l i z‖ ≤ a₁ l := by
        obtain ⟨x', hx', h₀, h₁, rfl⟩ := box_site (hSize l) (b l) hx hx₀ hx₁ hz
        exact (hB l hl.le i x' hx' h₀ h₁).2
      have hTx : trans (V l) (img h (b l) l y) h p =
          trans (moveC (U₀ l) (B l)) (ofs (img h (b l) l x) (endW h 0 s)) h p := by
        rw [hyEq]
        refine trans_local ((by omega : 4 * h + 2 ≤ 4 * h + 4).trans (hSize l)) ?_ p
        intro i z hz hz'
        obtain ⟨x', hx', h₀, h₁, rfl⟩ := box_site (hSize l) (b l) hx hx₀ hx₁
          (boxBond_of_end ((by omega : 4 * h + 2 ≤ 4 * h + 4).trans (hSize l)) s hz hz')
        exact (hB l hl.le i x' hx' h₀ h₁).1
      have hUcut : a₀ l ≤ cU := by linarith [h0_le l, hα₀c.trans hcU']
      have hTcut₀ : a₀ l ≤ cT := by
        have h := mul_nonneg hC₃.le hc.le
        nlinarith only [hScaledT, h0_le l, hα₀c, h]
      have hTcut₁ : a₁ l ≤ cT := by
        have h := mul_le_mul_of_nonneg_left hα₁c hC₃.le
        nlinarith only [hScaledT, h1_le l, h, hc.le]
      refine ⟨?_, fun Z => ?_⟩
      · rw [hyEq]
        exact hReal (U₀ l) (hU₀ l) (hSize l) _ (a₀ l)
          (by dsimp only [a₀, K]; positivity) hUcut hPt s p
      · rw [hTx, hyEq]
        exact hNear (U₀ l) (hU₀ l).gauge (hSize l) _ (a₀ l) (a₁ l)
          (by dsimp only [a₀, K]; positivity) (by dsimp only [a₁]; positivity)
          hTcut₀ hTcut₁ hPt (B l) hBnd s p Z
    have hTop : Rg h n 0 n 0 := by
      intro i
      have hLz : 0 ≤ Lz h ^ n := pow_nonneg (Lz_pos h).le _
      simp only [Pi.zero_apply, Hw_self, neg_zero, le_refl, true_and, add_zero]
      split_ifs <;> omega
    refine ⟨fun lam => retained_Qpcomp_eq_transport_sum h m k n hn c₀ (moveC U A) lam, fun p => ?_⟩
    have hMem := hGroup n 0 (nn h m k) hSize b U₀ (BchainV h m k U₀) (gchainV h m k U₀) Wf a₀
      (2 * α₁) (2 * α₀) hU₀ hDat hGauge (fun _ _ => rfl) hInput hDecay
      (by positivity) (by positivity) (by linarith [hα₀c.trans hcG']) (by linarith [hα₁c.trans hcG'])
      hBudgetG (carrier_le_complexified G hGc hconn) A (fun i x => (hA i x).1) hNorm n le_rfl 0
      (fun _ => dvd_zero _) hTop p
    obtain ⟨hUref, hPair⟩ := WB_pair_estimates G h n (nn h m k) b V U₀ ε hε hStep n
      le_rfl 0 (fun _ => dvd_zero _) hTop p
    have hExp : Real.exp (2 * ∑ l ∈ Finset.range n, ε l) ≤ 2 := by
      calc
        _ ≤ Real.exp (Real.log 2) := by
          apply Real.exp_le_exp.2
          have hC : 0 ≤ CT * C₃ := by positivity
          calc
            _ ≤ CT * C₃ * α₁ := by linarith only [hSum]
            _ ≤ CT * C₃ * c := mul_le_mul_of_nonneg_left hα₁c hC
            _ ≤ 2 * (CT * C₃ + 1) * c :=
              mul_le_mul_of_nonneg_right (by linarith only [hC]) hc.le
            _ ≤ Real.log 2 := hScaledLog
        _ = _ := Real.exp_log (by norm_num)
    have hSum0 : 0 ≤ ∑ l ∈ Finset.range n, ε l := Finset.sum_nonneg fun l _ => hε0 l
    have hValue (Z : Mat) : ‖Ad (retainedAverageTransport h m k n c₀ (moveC U A) p) Z‖ ≤ 2 * ‖Z‖ :=
      (hPair Z).1.trans (mul_le_mul_of_nonneg_right hExp (norm_nonneg _))
    have hInv (Z : Mat) : ‖Ad (retainedAverageTransport h m k n c₀ (moveC U A) p)⁻¹ Z‖ ≤ 2 * ‖Z‖ :=
      (hPair Z).2.1.trans (mul_le_mul_of_nonneg_right hExp (norm_nonneg _))
    refine ⟨hMem, hUref, fun Z => ⟨hValue Z, hInv Z, hs_Ad_of_op (NeZero.pos N) hValue Z,
      hs_Ad_of_op (NeZero.pos N) hInv Z, ?_⟩⟩
    have hTwoL : (1 : ℝ) ≤ 2 * L^4 := by
      have := one_le_pow₀ hLone (n := 4)
      linarith
    calc
      _ ≤ (Real.exp (2 * ∑ l ∈ Finset.range n, ε l) * (∑ l ∈ Finset.range n, ε l)) * ‖Z‖ :=
        (hPair Z).2.2
      _ ≤ (2 * (CT * C₃ * α₁ / 2)) * ‖Z‖ := by gcongr
      _ = CT * C₃ * α₁ * ‖Z‖ := by ring
      _ ≤ (2 * L^4) * (CT * C₃ * α₁ * ‖Z‖) := by
        simpa only [one_mul] using mul_le_mul_of_nonneg_right hTwoL (by positivity : 0 ≤ CT * C₃ * α₁ * ‖Z‖)
      _ = _ := by dsimp only [L]; ring
  refine ⟨c, CT, C₃, hc, hCT, hC₃.le, ?_⟩
  intro m k n _ hn hSize c₀ U hU A α₀ α₁ hα₀ hα₀c hα₁ hα₁c hA hP
  rcases hα₁.eq_or_lt with hr | hr
  · have hA0 (i x) : ‖A i x‖ ≤ 0 := by simpa only [← hr, zero_div] using (hA i x).2
    have hPos (e : ℝ) (he : 0 < e) (hec : e ≤ c) :=
      hPositive m k n hn hSize c₀ U hU A hα₀ hα₀c he hec
        (fun i x => ⟨(hA i x).1, (hA0 i x).trans (by positivity)⟩) hP
    have hBase := hPos c hc le_rfl
    refine ⟨hBase.1, fun p => ⟨(hBase.2 p).1, (hBase.2 p).2.1, fun Z => ?_⟩⟩
    obtain ⟨hVal, hInv, hS, hIS, _⟩ := (hBase.2 p).2.2 Z
    refine ⟨hVal, hInv, hS, hIS, ?_⟩
    simp only [← hr, mul_zero, zero_mul]
    apply le_of_forall_pos_le_add
    intro δ hδ
    let K := 2 * L ^ 4 * CT * C₃ * ‖Z‖
    have hK : 0 ≤ K := by dsimp only [K]; positivity
    let e := min c (δ / (K + 1))
    have he : 0 < e := lt_min hc (by positivity)
    have hE := (hPos e he (min_le_left _ _)).2 p |>.2.2 Z |>.2.2.2.2
    have hBound : K * e ≤ δ := by
      have hh : (K + 1) * e ≤ δ := by
        have := (le_div_iff₀ (show 0 < K + 1 by positivity)).1 (min_le_right c (δ / (K + 1)))
        linarith only [this]
      nlinarith only [hh, he]
    rw [zero_add]
    refine hE.trans ?_
    convert hBound using 1
    dsimp only [K, L]
    ring
  · exact hPositive m k n hn hSize c₀ U hU A hα₀ hα₀c hr hα₁c hA hP

/-- The block-average transport theorem on the original single block. -/
theorem retained_block_average_transports (G : GaugeGroup N) (hGc : IsClosed G.mats)
    (hconn : IsConnected (G.carrier : Set GLN)) (h : ℕ) (hh : 1 ≤ h) :
    RetainedBlockAverageTransportsTheorem G h :=
  retainedBlockAverageTransports_of_twoBlocks G h (twoBlockAverageTransportEstimates G hGc hconn h hh)

end

end CoreLean.RelativeAverage
