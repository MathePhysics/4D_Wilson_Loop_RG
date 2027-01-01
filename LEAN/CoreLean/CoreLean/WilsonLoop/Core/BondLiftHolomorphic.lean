module

public import CoreLean.SFAnalytic
public import CoreLean.SFAnalyticG
public import CoreLean.WilsonLoop.Core.BondLiftCovariance
public import CoreLean.WilsonLoop.Core.CutSource
public import CoreLean.WilsonLoop.ForMathlib.Analysis.Analytic.LinearMap

/-!
# The lifts of the source are holomorphic

Core, `def:chain-fields`, `eq:cut-source`: the lift `I_c` of a datum on a bond `c` of the layers, its adjoint, and the average at `c` are formed with the averages below `c` and with the inverse of `Q^{pl}𝓛⁰` on the faces. Where the averages are in the charts of the group mean and the inverse exists, they are holomorphic functions of the configuration.

* `CoreLean.RelativeAverage.analyticAt_faceLift`: the lift of a datum on one face.
* `CoreLean.MultiscaleAverages.analyticAt_compLift`: the composite lift.
* `CoreLean.SequenceOperators.exists_analyticAt_bondLift`: **the lift `I_c` and the average at `c` are holomorphic** in the setting of the lift.
* `CoreLean.SequenceOperators.analyticAt_bondLiftAdjoint`: so is the adjoint `I_c^*J`.
-/

@[expose] public section

open scoped Matrix.Norms.L2Operator Topology

noncomputable section

namespace CoreLean

variable {N : ℕ} {𝓔 : Type*} [NormedAddCommGroup 𝓔] [NormedSpace ℂ 𝓔]

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ
local notation "logM" => fun W : (Matrix (Fin N) (Fin N) ℂ)ˣ ↦ LogM (W : Matrix (Fin N) (Fin N) ℂ)

open Lattices SeqDom SequenceIndex LatticePaths BlockPaths AxialReference RetainedGauge RelativeAverage RegularAverages BoxGeometry LatticeKappa AverageHolo

namespace RelativeAverage

variable {n : ℕ} [NeZero n] {V : 𝓔 → Config N n} {p₀ : 𝓔} {y : Site n} {μ : Fin 4} {h : ℕ}

/-- **The part `Q^{pl}` of the average is holomorphic in the configuration**, where the loops of the bond are in the domain of the logarithm. -/
theorem analyticAt_Qpl (hV : ∀ ν z, AnalyticAt ℂ (fun p ↦ (V p ν z : Mat)) p₀) (hl : LoopsGood (V p₀) y μ h) : AnalyticAt ℂ (fun p ↦ Qpl (V p) y μ h) p₀ := by
  have hm₀ : moveC (V p₀) (0 : Form1 N n) = V p₀ := RelativeAverage.moveC_zero (V p₀)
  have hM₁ (ν : Fin 4) (z : Site n) : AnalyticAt ℂ (fun q : 𝓔 × Form1 N n ↦ (moveC (V q.1) q.2 ν z : Mat)) (p₀, 0) := by
    have h₁ : AnalyticAt ℂ (fun q : 𝓔 × Form1 N n ↦ q.2 ν z) (p₀, 0) :=
      (((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Site n ↦ Mat) z).comp (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 4 ↦ Site n → Mat) ν)).comp (ContinuousLinearMap.snd ℂ 𝓔 (Form1 N n))).analyticAt _
    have h₂ : AnalyticAt ℂ (fun q : 𝓔 × Form1 N n ↦ (V q.1 ν z : Mat)) (p₀, 0) := (hV ν z).comp_of_eq analyticAt_fst rfl
    simp only [moveC, Units.val_mul, expU_val]
    exact ((NormedSpace.exp_analytic _).comp_of_eq (h₁.fun_const_smul (c := Complex.I)) rfl).fun_mul h₂
  have hA : AnalyticAt ℂ (fun q : 𝓔 × Form1 N n ↦ (avgM (moveC (V q.1) q.2) y μ h : Mat)) (p₀, 0) :=
    avgM_analyticAt (fun q : 𝓔 × Form1 N n ↦ moveC (V q.1) q.2) hM₁ y μ h (by rw [hm₀]; exact hl)
  have hB : AnalyticAt ℂ (fun q : 𝓔 × Form1 N n ↦ (avgM (V q.1) y μ h : Mat)) (p₀, 0) := (avgM_analyticAt V hV y μ h hl).comp_of_eq analyticAt_fst rfl
  have hR : AnalyticAt ℂ (fun q : 𝓔 × Form1 N n ↦ ((avgM (moveC (V q.1) q.2) y μ h * (avgM (V q.1) y μ h)⁻¹ : GLN) : Mat)) (p₀, 0) := by
    simp only [Units.val_mul]
    exact hA.fun_mul (inv_analyticAt hB)
  have hdom : ‖((avgM (moveC (V p₀) (0 : Form1 N n)) y μ h * (avgM (V p₀) y μ h)⁻¹ : GLN) : Mat) - 1‖ < 1 := by
    rw [hm₀, mul_inv_cancel, Units.val_one, sub_self, norm_zero]
    exact one_pos
  have hL : AnalyticAt ℂ (fun q : 𝓔 × Form1 N n ↦ (1 / Complex.I : ℂ) • LogM ((avgM (moveC (V q.1) q.2) y μ h * (avgM (V q.1) y μ h)⁻¹ : GLN) : Mat)) (p₀, 0) :=
    ((analyticOnNhd_LogM (N := N) _ hdom).comp_of_eq hR rfl).fun_const_smul (c := (1 / Complex.I : ℂ))
  have h₁ : AnalyticAt ℂ (fun p ↦ fderiv ℂ (fun B : Form1 N n ↦ (1 / Complex.I : ℂ) • LogM ((avgM (moveC (V p) B) y μ h * (avgM (V p) y μ h)⁻¹ : GLN) : Mat)) 0) p₀ :=
    SFAnalytic.analyticAt_partial_fderiv (fun q : 𝓔 × Form1 N n ↦ (1 / Complex.I : ℂ) • LogM ((avgM (moveC (V q.1) q.2) y μ h * (avgM (V q.1) y μ h)⁻¹ : GLN) : Mat)) hL
  exact h₁.fun_const_smul (c := (((2 * h + 1 : ℕ) : ℂ))⁻¹)

/-- **The lift `𝓛⁰` is holomorphic in the configuration and the datum**, where the transports of the block are in the chart. -/
theorem analyticAt_faceLift₀ (hV : ∀ ν z, AnalyticAt ℂ (fun p ↦ (V p ν z : Mat)) p₀) (hg : GoodAt (V p₀) y h) {Z : 𝓔 → Mat} (hZ : AnalyticAt ℂ Z p₀) : AnalyticAt ℂ (fun p ↦ faceLift₀ (V p) y μ h (Z p)) p₀ := by
  refine analyticAt_pi_iff.2 fun ν ↦ analyticAt_pi_iff.2 fun z ↦ ?_
  simp only [faceLift₀_apply]
  refine Finset.analyticAt_fun_sum _ fun x _ ↦ ?_
  have ht : AnalyticAt ℂ (fun p ↦ (trans (V p) y h x : Mat)) p₀ := trans_analyticAt V hV y h x (hg.1 x) ((hg.2 x).trans (by norm_num))
  split_ifs
  · simp only [Ad, inv_inv]
    exact (((inv_analyticAt ht).fun_mul hZ).fun_mul ht).fun_const_smul (c := ((2 * h + 1 : ℕ) : ℂ))
  · exact analyticAt_const

/-- **The lift of a datum on one face is holomorphic in the configuration and the datum** (Core, `def:chain-fields`), where the transports and the loops are in the charts and `Q^{pl}𝓛⁰` is invertible. -/
theorem analyticAt_faceLift (hV : ∀ ν z, AnalyticAt ℂ (fun p ↦ (V p ν z : Mat)) p₀) (hg : GoodAt (V p₀) y h) (hl : LoopsGood (V p₀) y μ h) (hu : IsUnit (faceMean (V p₀) y μ h)) {Z : 𝓔 → Mat} (hZ : AnalyticAt ℂ Z p₀) :
    AnalyticAt ℂ (fun p ↦ faceLift (V p) y μ h (Z p)) p₀ := by
  obtain ⟨T, hT⟩ : ∃ T : 𝓔 → Mat →L[ℂ] Mat, ∀ p, T p = Module.End.toContinuousLinearMap Mat (faceMean (V p) y μ h) := ⟨_, fun _ ↦ rfl⟩
  have hTa : AnalyticAt ℂ T p₀ := by
    have h₁ : AnalyticAt ℂ (fun p ↦ LinearMap.toContinuousLinearMap (faceMean (V p) y μ h)) p₀ :=
      analyticAt_toContinuousLinearMap_iff.2 fun X ↦ (analyticAt_Qpl hV hl).clm_apply (analyticAt_faceLift₀ (μ := μ) hV hg (Z := fun _ ↦ X) analyticAt_const)
    exact h₁.congr (.of_forall fun p ↦ (hT p).symm)
  have hinv (p : 𝓔) : Ring.inverse (T p) = Module.End.toContinuousLinearMap Mat (Ring.inverse (faceMean (V p) y μ h)) := by
    rw [hT p]
    exact (map_ringInverse (Module.End.toContinuousLinearMap Mat) (faceMean (V p) y μ h)).symm
  have hT₀ : IsUnit (T p₀) := by
    rw [hT p₀]
    exact hu.map (Module.End.toContinuousLinearMap Mat)
  obtain ⟨u, hu'⟩ : ∃ u : (Mat →L[ℂ] Mat)ˣ, (u : Mat →L[ℂ] Mat) = T p₀ := hT₀
  have h₂ : AnalyticAt ℂ (fun p ↦ Ring.inverse (T p)) p₀ := AnalyticAt.comp_of_eq (g := Ring.inverse) (f := T) (x := p₀) (y := (u : Mat →L[ℂ] Mat)) (analyticAt_inverse (𝕜 := ℂ) (A := Mat →L[ℂ] Mat) u) hTa hu'.symm
  have h₃ : AnalyticAt ℂ (fun p ↦ Ring.inverse (faceMean (V p) y μ h) (Z p)) p₀ := by
    refine (h₂.clm_apply hZ).congr (.of_forall fun p ↦ ?_)
    beta_reduce
    rw [hinv p]
    rfl
  exact analyticAt_faceLift₀ (μ := μ) hV hg h₃

end RelativeAverage

namespace MultiscaleAverages

variable {h m k : ℕ}

/-- **The composite lift is holomorphic** (Core, `def:chain-fields`), where the lifts of the faces are, along a family `P` of bonds of the levels which contains, with a bond, the bonds of the face between its blocks. -/
theorem analyticAt_compLift {U : 𝓔 → Config N (nn h m k 0)} {p₀ : 𝓔} {P : ∀ l, Fin 4 → Site (nn h m k l) → Prop} : ∀ {j : ℕ}, j ≤ k →
    (∀ l < j, ∀ κ y, P (l + 1) κ y → ∀ z, Bm (up h m k l y) h z → Bm (up h m k l (y + unit _ κ)) h (z + unit _ κ) → P l κ z) →
    (∀ l < j, ∀ κ y, P (l + 1) κ y → ∀ Z : 𝓔 → Mat, AnalyticAt ℂ Z p₀ → AnalyticAt ℂ (fun p ↦ faceLift (Mpow h m k (fun _ ↦ True) logM (U p) l) (up h m k l y) κ h (Z p)) p₀) →
    ∀ {C : 𝓔 → Form1 N (nn h m k j)}, (∀ p κ y, C p κ y ≠ 0 → P j κ y) → AnalyticAt ℂ C p₀ → AnalyticAt ℂ (fun p ↦ compLift h m k (U p) j (C p)) p₀
  | 0, _, _, _, _, _, hC => hC
  | j + 1, hj, hP, hQ, C, hC, hCa => by
    refine analyticAt_compLift (j := j) (by omega) (fun l hl ↦ hP l (by omega)) (fun l hl ↦ hQ l (by omega)) (C := fun p ↦ stepLift h m k j (Mpow h m k (fun _ ↦ True) logM (U p) j) (C p)) (fun p κ z hz ↦ ?_) ?_
    · obtain ⟨y', h₀, hm, hp⟩ : ∃ y', C p κ y' ≠ 0 ∧ Bm (up h m k j y') h z ∧ Bm (up h m k j (y' + unit _ κ)) h (z + unit _ κ) := exists_of_stepLift_apply_ne_zero (by omega) hz
      exact hP j (by omega) κ y' (hC p κ y' h₀) z hm hp
    · simp only [stepLift_apply]
      refine Finset.analyticAt_fun_sum _ fun κ _ ↦ Finset.analyticAt_fun_sum _ fun y _ ↦ ?_
      by_cases h₀ : P (j + 1) κ y
      · exact hQ j (by omega) κ y h₀ (fun p ↦ C p κ y) (analyticAt_pi_iff.1 (analyticAt_pi_iff.1 hCa κ) y)
      · refine (analyticAt_const (v := (0 : Form1 N (nn h m k j)))).congr (.of_forall fun p ↦ ?_)
        have h₁ : C p κ y = 0 := by_contra fun h₁ ↦ h₀ (hC p κ y h₁)
        beta_reduce
        rw [h₁, map_zero]

end MultiscaleAverages

namespace SequenceOperators

open MultiscaleAverages SequenceAverages RetainedUnit WalkLocal ConcretePairing PairConcrete BlockFormDirichlet RetainedVariational

variable [NeZero N] {G : GaugeGroup N}

/-- **The lift `I_c` and the average at `c` are holomorphic in the configuration** (Core, `def:chain-fields`, `eq:cut-source`), for `L ≥ 3` and a constant `a > 0` which depends on `L` and `G` only: at a configuration which is `e^{iX}U` on the bonds in and between the blocks of `c`, for `U` and `X` in the setting of the lift with the constant `a`. Only these bonds are read. -/
theorem exists_analyticAt_bondLift (G : GaugeGroup N) [CompactSpace G.carrier] {L : ℕ} (hL : 3 ≤ L) :
    ∃ a > (0 : ℝ), ∀ (S : SeqDom), S.L = L → 2 ≤ S.mT → ∀ {𝓔 : Type*} [NormedAddCommGroup 𝓔] [NormedSpace ℂ 𝓔] {W : 𝓔 → Config N (SequenceAverages.N0 S)} {p₀ : 𝓔} {U : Config N (SequenceAverages.N0 S)} {X : Form1 N (SequenceAverages.N0 S)} {c : LBond S}, IsBondLiftSetting G a U X c →
      (∀ i x, (S.ef x, i) ∈ S.Bc c.1.1 c.1.2.1 c.1.2.2 → W p₀ i x = moveC U X i x) → (∀ i x, (S.ef x, i) ∈ S.Bc c.1.1 c.1.2.1 c.1.2.2 → AnalyticAt ℂ (fun p ↦ (W p i x : Mat)) p₀) →
      (∀ Z : Mat, AnalyticAt ℂ (fun p ↦ bondLift S (W p) c Z) p₀) ∧ ∀ A : Form1 N (SequenceAverages.N0 S), AnalyticAt ℂ (fun p ↦ Qseq S (fun _ ↦ True) logM (W p) A c) p₀ := by
  classical
  obtain ⟨h, hh, hLh⟩ : ∃ h, 1 ≤ h ∧ (L - 1) / 2 = h := ⟨_, by omega, rfl⟩
  obtain ⟨c₁, hc₁, K₁, hK₁, hloops⟩ := exists_loopsIn_moveC_of_regionBoundsOn G G.isClosed_mats hh
  obtain ⟨ε₂, hε₂, hunit⟩ := exists_isUnit_faceMean N h
  obtain ⟨ε, hε, hval⟩ := exists_Mpow_moveC_eq_on_boxBond G G.isClosed_mats hh (lt_min (show (0 : ℝ) < 1 / 4 by norm_num) hε₂)
  obtain ⟨ρ, hρ⟩ : ∃ ρ : ℝ, ρ = (2 ^ 14 * 4 ^ (2 * h + 1))⁻¹ := ⟨_, rfl⟩
  have hρ₀ : 0 < ρ := by rw [hρ]; positivity
  obtain ⟨c₂, hc₂, hrad⟩ := Real.exists_pos_forall_exp_mul_sub_one_le hK₁ hρ₀
  obtain ⟨e, he_def⟩ : ∃ e : ℝ, e = min (min c₁ ε) (c₂ / 2) := ⟨_, rfl⟩
  have he : 0 < e := by rw [he_def]; exact lt_min (lt_min hc₁ hε) (half_pos hc₂)
  have he₁ : e ≤ c₁ := by rw [he_def]; exact (min_le_left _ _).trans (min_le_left _ _)
  have he₂ : e ≤ ε := by rw [he_def]; exact (min_le_left _ _).trans (min_le_right _ _)
  have he₃ : e ≤ c₂ / 2 := by rw [he_def]; exact min_le_right _ _
  have hL₀ : (0 : ℝ) < (L : ℝ) ^ 2 := pow_pos (Nat.cast_pos.2 (by omega)) 2
  refine ⟨e / (L : ℝ) ^ 2, div_pos he hL₀, fun S hSL hmT 𝓔 _ _ W p₀ U X c hc hW hWa ↦ ?_⟩
  obtain rfl : hS S = h := by rw [hS, hSL, hLh]
  subst hSL
  have hae : e / (S.L : ℝ) ^ 2 ≤ e := div_le_self he.le (one_le_pow₀ (Nat.one_le_cast.2 S.Lpos))
  have hn : ∀ l, 4 * hS S + 4 ≤ nn (hS S) S.mT S.k l := nn_ge_of S hL hmT
  obtain ⟨Q, hQ⟩ : ∃ Q : Set (Site (SequenceAverages.N0 S)), Q = S.ef ⁻¹' S.blocks c.1.1 c.1.2.1 c.1.2.2 := ⟨_, rfl⟩
  have hY : IsBlockClosed c.1.1 (sitesWithBlocksIn S Q) := isBlockClosed_sitesWithBlocksIn S Q c.1.1
  -- the family which is `e^{iX}U` off the bonds in and between the blocks of `c`
  obtain ⟨W', hW'⟩ : ∃ W' : 𝓔 → Config N (SequenceAverages.N0 S), ∀ p i x, W' p i x = if (S.ef x, i) ∈ S.Bc c.1.1 c.1.2.1 c.1.2.2 then W p i x else moveC U X i x := ⟨_, fun _ _ _ ↦ rfl⟩
  have hWW' (p : 𝓔) (i : Fin 4) (x : Site (SequenceAverages.N0 S)) (hx : (S.ef x, i) ∈ S.Bc c.1.1 c.1.2.1 c.1.2.2) : W p i x = W' p i x := by rw [hW', ite_eq_left hx]
  have hW₀ : W' p₀ = moveC U X := by
    funext i x
    rw [hW']
    split_ifs with hx
    · exact hW i x hx
    · rfl
  have hWa' (i : Fin 4) (x : Site (SequenceAverages.N0 S)) : AnalyticAt ℂ (fun p ↦ (W' p i x : Mat)) p₀ := by
    simp only [hW']
    split_ifs with hx
    · exact hWa i x hx
    · exact analyticAt_const
  -- the bounds on the bonds of the lower levels
  have hR : RegionBoundsOn S c.1.1 (sitesWithBlocksIn S Q) U X e e := fun l hl b hb ↦ by
    obtain ⟨h₁, h₂⟩ := Form1.mem_bondsIn.1 hb
    rw [hQ] at h₁ h₂
    refine ⟨(hc.plaqLeOnRegion (div_pos he hL₀).le hl h₁.2 h₂.2).mono (le_of_eq ?_), (hc.normLeOnRegion (div_pos he hL₀).le hl h₁.2 h₂.2).mono ?_⟩
    · rw [div_mul_cancel₀ _ hL₀.ne']
    · exact mul_le_mul_of_nonneg_right hae (by positivity)
  have hlp := hloops rfl c.2.1 hc.mem_carrier he.le he₁ he.le he₁ hR
  have h1N : ‖(1 : Mat)‖ * ‖(1 : Mat)‖ ≤ 1 := (mul_le_mul (norm_one_mat_le (N := N)) (norm_one_mat_le (N := N)) (norm_nonneg _) zero_le_one).trans (mul_one (1 : ℝ)).le
  -- the charts at the lower levels
  have hgood : ∀ l < c.1.1, ∀ b ∈ Form1.bondsIn (· ∈ sitesWithBlocksIn S Q (l + 1)), GoodAt (Mpow (hS S) S.mT S.k (fun _ ↦ True) logM (moveC U X) l) (up (hS S) S.mT S.k l b.2) (hS S) ∧
      GoodAt (Mpow (hS S) S.mT S.k (fun _ ↦ True) logM (moveC U X) l) (cPlus (up (hS S) S.mT S.k l b.2) b.1 (hS S)) (hS S) ∧ LoopsGood (Mpow (hS S) S.mT S.k (fun _ ↦ True) logM (moveC U X) l) (up (hS S) S.mT S.k l b.2) b.1 (hS S) := by
    intro l hl b hb
    have hlk : l < S.k := hl.trans_le c.2.1
    obtain ⟨-, -, A', hA'⟩ := hval hlk (fun i _ ↦ hn i) U hc.mem_carrier X b.1 b.2 ((hR l hl b hb).1.mono (by gcongr)) ((hR l hl b hb).2.mono (by gcongr))
    have h₁ := goodAt_gauge_of_loopsIn_of_le (u := fun _ ↦ (1 : GLN)) (K := 1) (by have := hn l; omega) hρ₀.le le_rfl (by rw [hρ, one_mul]; exact (mul_inv_cancel₀ (by positivity)).le)
      ((hlp l hl b hb).mono fun W hW ↦ hW.trans (hrad _ (by linarith only [he₃]))) (fun ν z hz ↦ ?_) (by rw [_root_.inv_one, Units.val_one]; exact h1N)
      (by rw [_root_.inv_one, Units.val_one]; exact h1N)
    · rwa [cfg_gauge_one] at h₁
    · obtain ⟨h₃, h₄⟩ := hA' ν z hz
      rw [h₃]
      exact WilsonLoop.norm_expU_mul_le_two (by rw [norm_smul, Complex.norm_I, one_mul]; exact h₄.trans (min_le_left _ _)) (RetainedRegionalRegularAverages.chartLevels_real G.isClosed_mats _ _ _ U hc.mem_carrier l ν z)
  have hQG : ∀ l ≤ c.1.1, ∀ b ∈ Form1.bondsIn (· ∈ sitesWithBlocksIn S Q l), SFCov.QGood1 (hS S) S.mT S.k (moveC U X) l b.1 b.2 := SFCov.QGood1_of_isBlockClosed c.2.1 hY hgood
  have hcQ : (c.1.2.2, crd S c.1.1 c.1.2.1) ∈ Form1.bondsIn (· ∈ sitesWithBlocksIn S Q c.1.1) := by rw [hQ]; exact crd_mem_bondsIn_sitesWithBlocksIn c
  refine ⟨fun Z ↦ ?_, fun A ↦ ?_⟩
  · refine AnalyticAt.congr (f := fun p ↦ bondLift S (W' p) c Z) ?_ (.of_forall fun p ↦ by beta_reduce; rw [bondLift_congr (U := W p) (U' := W' p) fun i x hx ↦ hWW' p i x hx])
    refine analyticAt_compLift (U := W') (P := IsFaceBond S c) c.2.1 (fun l hl κ y hy z hz hz' ↦ hy.of_bm hl hz hz') (fun l hl κ y hy Z' hZ' ↦ ?_) (C := fun _ ↦ bondSingle S c Z) (fun _ κ y hy ↦ isFaceBond_of_bondSingle_ne_zero (Z := Z) c hy) analyticAt_const
    have hlk : l < S.k := hl.trans_le c.2.1
    have hb : (κ, y) ∈ Form1.bondsIn (· ∈ sitesWithBlocksIn S Q (l + 1)) := by
      rw [hQ]
      exact Form1.mem_bondsIn.2 ⟨⟨hlk, hy.blockN_subset_blocks.1⟩, hlk, hy.blockN_subset_blocks.2⟩
    obtain ⟨hg₁, hg₂, hl₁⟩ := hgood l hl (κ, y) hb
    -- the averages on the two blocks of the bond, continued by `1`
    obtain ⟨V, hV⟩ : ∃ V : 𝓔 → Config N (nn (hS S) S.mT S.k l), ∀ p, V p = SFAnalytic.boxCfg (hS S) (Mpow (hS S) S.mT S.k (fun _ ↦ True) logM (W' p) l) (up (hS S) S.mT S.k l y) κ := ⟨_, fun _ ↦ rfl⟩
    have hVM (p : 𝓔) (ν : Fin 4) (z : Site (nn (hS S) S.mT S.k l)) (hz : BoxBond (up (hS S) S.mT S.k l y) (hS S) κ ν z) : Mpow (hS S) S.mT S.k (fun _ ↦ True) logM (W' p) l ν z = V p ν z := by
      rw [hV p]
      exact SFAnalytic.boxCfg_eq (hS S) _ _ κ ν z hz.1 hz.2
    have h42 : 4 * hS S + 2 ≤ nn (hS S) S.mT S.k l := by have := hn l; omega
    have hVa (ν : Fin 4) (z : Site (nn (hS S) S.mT S.k l)) : AnalyticAt ℂ (fun p ↦ (V p ν z : Mat)) p₀ := by
      simp only [hV]
      refine SFAnalytic.boxCfg_analyticAt (hS S) (fun p ↦ Mpow (hS S) S.mT S.k (fun _ ↦ True) logM (W' p) l) (up (hS S) S.mT S.k l y) κ (fun ν z hz ↦ ?_) ν z
      refine SFAnalytic.Mpow_analyticAt W' hWa' hn l hlk.le ν z ?_
      rw [hW₀]
      have hq : SFCov.QGood1 (hS S) S.mT S.k (moveC U X) (l + 1) κ y := hQG (l + 1) hl (κ, y) hb
      exact hq.2.2.2 ν z hz
    have hV₀ (ν : Fin 4) (z : Site (nn (hS S) S.mT S.k l)) (hz : BoxBond (up (hS S) S.mT S.k l y) (hS S) κ ν z) : Mpow (hS S) S.mT S.k (fun _ ↦ True) logM (moveC U X) l ν z = V p₀ ν z := by rw [← hVM p₀ ν z hz, hW₀]
    have hg₀ : GoodAt (V p₀) (up (hS S) S.mT S.k l y) (hS S) := (goodAt_local h42 fun ν z hz hz' ↦ hV₀ ν z ⟨Or.inl hz, Or.inl hz'⟩).1 hg₁
    have hl₀ : LoopsGood (V p₀) (up (hS S) S.mT S.k l y) κ (hS S) := (loopsGood_local h42 fun ν z hz hz' ↦ hV₀ ν z ⟨hz, hz'⟩).1 hl₁
    obtain ⟨-, hp, A', hA'⟩ := hval hlk (fun i _ ↦ hn i) U hc.mem_carrier X κ y ((hR l hl (κ, y) hb).1.mono (by gcongr)) ((hR l hl (κ, y) hb).2.mono (by gcongr))
    have hu₀ : IsUnit (faceMean (V p₀) (up (hS S) S.mT S.k l y) κ (hS S)) := by
      have h₁ : IsUnit (faceMean (moveC (RetainedRegionalRegularAverages.chartLevels G (hS S) S.mT S.k U l) A') (up (hS S) S.mT S.k l y) κ (hS S)) :=
        hunit _ A' (hn l) _ κ (fun ν z _ ↦ G.unitary _ (RetainedRegionalRegularAverages.chartLevels_real G.isClosed_mats _ _ _ U hc.mem_carrier l ν z)) (fun μ' ν' z hz ↦ (hp μ' ν' z hz).trans (min_le_right _ _)) fun ν z hz ↦ (hA' ν z hz).2.trans (min_le_right _ _)
      rwa [faceMean_congr h42 (V' := V p₀) fun ν z hz ↦ by rw [← hV₀ ν z hz, (hA' ν z hz).1]] at h₁
    refine (analyticAt_faceLift (μ := κ) hVa hg₀ hl₀ hu₀ hZ').congr (.of_forall fun p ↦ ?_)
    beta_reduce
    rw [faceLift_congr h42 (V := Mpow (hS S) S.mT S.k (fun _ ↦ True) logM (W' p) l) (V' := V p) fun ν z hz ↦ hVM p ν z hz]
  · refine AnalyticAt.congr (f := fun p ↦ Qseq S (fun _ ↦ True) logM (W' p) A c) ?_ (.of_forall fun p ↦ (Qseq_congr_config_Bc A c fun i x hx ↦ hWW' p i x hx).symm)
    simp only [SequenceAverages.Qseq_apply]
    refine SFAnalytic.Qcomp_analyticAt W' hWa' hn A c.1.1 c.2.1 c.1.2.2 _ ?_
    rw [hW₀]
    exact hQG c.1.1 le_rfl _ hcQ

/-- **The adjoint `I_c^*J` is holomorphic in the configuration and the form** (Core, `eq:cut-source`), where the lift `I_c` is. -/
theorem analyticAt_bondLiftAdjoint {S : SeqDom} (hG : G.LieInput) {W : 𝓔 → Config N (SequenceAverages.N0 S)} {J : 𝓔 → Form1 N (SequenceAverages.N0 S)} {p₀ : 𝓔} {c : LBond S} (hI : ∀ Z : Mat, AnalyticAt ℂ (fun p ↦ bondLift S (W p) c Z) p₀)
    (hJ : ∀ i x, (S.ef x, i) ∈ S.Bc c.1.1 c.1.2.1 c.1.2.2 → AnalyticAt ℂ (fun p ↦ J p i x) p₀) : AnalyticAt ℂ (fun p ↦ bondLiftAdjoint hG (W p) (J p) c) p₀ := by
  classical
  -- the form which vanishes off the bonds in and between the blocks of `c`
  obtain ⟨J', hJ'⟩ : ∃ J' : 𝓔 → Form1 N (SequenceAverages.N0 S), ∀ p i x, J' p i x = if (S.ef x, i) ∈ S.Bc c.1.1 c.1.2.1 c.1.2.2 then J p i x else 0 := ⟨_, fun _ _ _ ↦ rfl⟩
  have hJa (i : Fin 4) (x : Site (SequenceAverages.N0 S)) : AnalyticAt ℂ (fun p ↦ J' p i x) p₀ := by
    simp only [hJ']
    split_ifs with hx
    · exact hJ i x hx
    · exact analyticAt_const
  have hac : ((c.ac ^ 4 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (pow_pos (LBond.ac_pos c) 4).ne'
  have hN : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne N)
  have hP (Z : Mat) : AnalyticAt ℂ (fun p ↦ pairForm1 (aC S) (J' p) (bondLift S (W p) c Z)) p₀ := by
    simp only [pairForm1_apply', wpair_apply]
    refine Finset.analyticAt_fun_sum _ fun i _ ↦ Finset.analyticAt_fun_sum _ fun x _ ↦ analyticAt_const.fun_mul ?_
    exact SFAnalytic.ntr_analyticAt ((hJa i x).fun_mul (analyticAt_pi_iff.1 (analyticAt_pi_iff.1 (hI Z) i) x))
  -- the entries of the transpose
  have hT (p : 𝓔) (a b : Fin N) : retainedNestedLayerTranspose (bondLiftSum S (W p)) (J' p) c a b = (N : ℂ) * ((((c.ac ^ 4 : ℝ) : ℂ))⁻¹ * pairForm1 (aC S) (J' p) (bondLift S (W p) c (Matrix.single b a 1))) := by
    have h₁ : pairLB S N (retainedNestedLayerTranspose (bondLiftSum S (W p)) (J' p)) (Pi.single c (Matrix.single b a 1)) = pairForm1 (aC S) (J' p) (bondLiftSum S (W p) (Pi.single c (Matrix.single b a 1))) :=
      transpose_spec (pairLB S N) (pairForm1 (aC S)) (pairLB_nondegenerate S N) (bondLiftSum S (W p)) (J' p) (Pi.single c (Matrix.single b a 1))
    rw [pairLB_single, bondLiftSum_single] at h₁
    rw [← h₁, ntr, Matrix.trace_mul_single, inv_mul_cancel_left₀ hac]
    simp only [MulOpposite.op_one, one_smul]
    rw [mul_inv_cancel_left₀ hN]
  have hTa : AnalyticAt ℂ (fun p ↦ retainedNestedLayerTranspose (bondLiftSum S (W p)) (J' p) c) p₀ := by
    have h₁ (p : 𝓔) : retainedNestedLayerTranspose (bondLiftSum S (W p)) (J' p) c = ∑ a, ∑ b, ((N : ℂ) * ((((c.ac ^ 4 : ℝ) : ℂ))⁻¹ * pairForm1 (aC S) (J' p) (bondLift S (W p) c (Matrix.single b a 1)))) • Matrix.single a b (1 : ℂ) :=
      WalkFamilies.mat_eq_sum_entries _ (fun a b ↦ (N : ℂ) * ((((c.ac ^ 4 : ℝ) : ℂ))⁻¹ * pairForm1 (aC S) (J' p) (bondLift S (W p) c (Matrix.single b a 1)))) fun a b ↦ hT p a b
    simp only [h₁]
    exact WalkFamilies.analyticAt_sum_single (fun a b p ↦ (N : ℂ) * ((((c.ac ^ 4 : ℝ) : ℂ))⁻¹ * pairForm1 (aC S) (J' p) (bondLift S (W p) c (Matrix.single b a 1)))) fun a b ↦ analyticAt_const.fun_mul (analyticAt_const.fun_mul (hP (Matrix.single b a 1)))
  obtain ⟨π, hπ⟩ : ∃ π : Mat →L[ℂ] Mat, ∀ Y, π Y = piProj hG Y := ⟨LinearMap.toContinuousLinearMap ⟨⟨piProj hG, proj_add hG⟩, proj_smul hG⟩, fun _ ↦ rfl⟩
  refine ((π.analyticAt _).comp_of_eq hTa rfl).congr (.of_forall fun p ↦ ?_)
  change π (retainedNestedLayerTranspose (bondLiftSum S (W p)) (J' p) c) = bondLiftAdjoint hG (W p) (J p) c
  rw [hπ, ← bondLiftAdjoint_apply]
  exact bondLiftAdjoint_congr hG (fun _ _ _ ↦ rfl) fun i x hx ↦ by rw [hJ', ite_eq_left hx]

end SequenceOperators

end CoreLean

end
