module

public import CoreLean.QLie
public import CoreLean.StepPartsReal
public import CoreLean.ULPG
public import CoreLean.WilsonLoop.Core.AdStableCurves
public import CoreLean.WilsonLoop.Core.AverageOrderMoved
public import CoreLean.WilsonLoop.Core.BondLiftHolomorphic
public import CoreLean.WilsonLoop.Core.ComplexAverageUnitary
public import CoreLean.WilsonLoop.GaugeGroup.UnitaryComplexified

/-!
# The lifts of the source are real at real configurations

Core, `def:chain-fields`, `eq:cut-source`, with `lem:average-lift`: at a configuration with values in `G` the lift `I_c` and the average at `c` map fields with values in `𝔤` to such fields, and so does the adjoint of the lift.

* `CoreLean.RelativeAverage.faceLift_mem_lie`: the lift of a datum on one face.
* `CoreLean.MultiscaleAverages.compLift_mem_lie`: the composite lift.
* `CoreLean.SequenceOperators.exists_bondLift_mem_lie`: **the lift `I_c` and the average at `c` are real** in the setting of the lift.
* `CoreLean.SequenceOperators.bondLiftAdjoint_mem_lie`: so is the adjoint `I_c^*J`.
-/

@[expose] public section

open scoped Matrix.Norms.L2Operator Topology

noncomputable section

namespace CoreLean

variable {N : ℕ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ
local notation "logM" => fun W : (Matrix (Fin N) (Fin N) ℂ)ˣ ↦ LogM (W : Matrix (Fin N) (Fin N) ℂ)

open Lattices SeqDom SequenceIndex LatticePaths BlockPaths AxialReference RetainedGauge RelativeAverage RegularAverages BoxGeometry LatticeKappa AverageHolo

namespace RelativeAverage

variable {n : ℕ} [NeZero n] {G : GaugeGroup N} {V : Config N n} {y : Site n} {μ : Fin 4} {h : ℕ}

/-- **The lift of a datum on one face is real** (Core, `def:chain-fields`, `lem:average-lift`), at a configuration with values in `G` at which the linear part of the average is real. -/
theorem faceLift_mem_lie (hG : G.LieInput) (hGc : IsClosed G.mats) (hn : 4 * h + 2 ≤ n) (hV : ∀ ν z, V ν z ∈ G.carrier) (hg : GoodAt V y h) (hg' : GoodAt V (cPlus y μ h) h) (hl : LoopsGood V y μ h)
    (hray : QLie.RayLie G V y μ h) {Z : Mat} (hZ : Z ∈ G.lie) (ν : Fin 4) (z : Site n) : faceLift V y μ h Z ν z ∈ G.lie := by
  classical
  -- the transports of the block preserve `𝔤`
  have hT (x : Pts h) {T : Mat} (hT : T ∈ G.lie) : Ad (trans V y h x)⁻¹ T ∈ G.lie := by
    have h₁ : trans V y h x ∈ (GaugeGroup.lieCSubmodule hG).adStabilizer := trans_mem_adStabilizer (W := GaugeGroup.lieCSubmodule hG) (fun ν z ↦ GaugeGroup.carrier_le_adStabilizer_lieC hG (hV ν z)) hg x
    have h₂ : ((trans V y h x : GLN) : Mat) ∈ Matrix.unitaryGroup (Fin N) ℂ := RetainedUnit.trans_unitary hV hg x
    have h₃ : (((trans V y h x)⁻¹ : GLN) : Mat) ∈ Matrix.unitaryGroup (Fin N) ℂ := by
      rw [RelativeAverage.coe_inv_eq_star_of_mem_unitaryGroup h₂]
      exact Unitary.star_mem h₂
    refine GaugeGroup.mem_lie_of_mem_lieC_of_conjTranspose_eq (Submodule.Ad_mem_of_mem_adStabilizer (W := GaugeGroup.lieCSubmodule hG) (inv_mem h₁) (G.lie_subset_lieC hT)) ?_
    rw [SmallFieldDecay.Ad_conjTranspose h₃, hT.1]
  have hlift₀ {T : Mat} (hT' : T ∈ G.lie) (ν : Fin 4) (z : Site n) : faceLift₀ V y μ h T ν z ∈ G.lie := by
    rw [faceLift₀_apply]
    refine hG.sum_mem _ fun x _ ↦ ?_
    split_ifs
    · have h₁ : (((2 * h + 1 : ℕ) : ℝ) : ℂ) • Ad (trans V y h x)⁻¹ T ∈ G.lie := G.smul_mem_lie (hT x hT') ((2 * h + 1 : ℕ) : ℝ)
      rwa [Complex.ofReal_natCast] at h₁
    · exact G.zero_mem_lie
  have hmean {T : Mat} (hT' : T ∈ G.lie) : faceMean V y μ h T ∈ G.lie := by
    have h₁ : Qlin V y μ h (faceLift₀ V y μ h T) = Qpl V y μ h (faceLift₀ V y μ h T) := (carriedByFace_faceLift₀ hn V y μ T).Qlin_eq_Qpl hn hg hg' hl
    have h₂ : Qlin V y μ h (faceLift₀ V y μ h T) ∈ G.lie := QLie.Qlin_mem_lie hG hGc hray (hlift₀ hT')
    rw [h₁] at h₂
    exact h₂
  change faceLift₀ V y μ h (Ring.inverse (faceMean V y μ h) Z) ν z ∈ G.lie
  refine hlift₀ ?_ ν z
  by_cases hu : IsUnit (faceMean V y μ h)
  · -- the restriction to `𝔤` is injective, hence onto
    have hinv (X : Mat) : Ring.inverse (faceMean V y μ h) (faceMean V y μ h X) = X := congrFun (congrArg DFunLike.coe (Ring.inverse_mul_cancel (faceMean V y μ h) hu)) X
    obtain ⟨f, hf⟩ : ∃ f : GaugeGroup.lieSubmodule hG →ₗ[ℝ] GaugeGroup.lieSubmodule hG, ∀ X, (f X : Mat) = faceMean V y μ h X :=
      ⟨((faceMean V y μ h).restrictScalars ℝ).restrict (fun T hT' ↦ hmean hT'), fun _ ↦ rfl⟩
    have hinj : Function.Injective f := fun X X' hX ↦ by
      have h₁ : faceMean V y μ h X = faceMean V y μ h X' := by rw [← hf X, ← hf X', hX]
      exact Subtype.ext (by rw [← hinv X, h₁, hinv X'])
    have hfin : FiniteDimensional ℝ (GaugeGroup.lieSubmodule hG) := inferInstance
    obtain ⟨T, hT'⟩ : ∃ T, f T = ⟨Z, hZ⟩ := LinearMap.injective_iff_surjective.1 hinj ⟨Z, hZ⟩
    have h₂ : faceMean V y μ h T = Z := by rw [← hf T, hT']
    rw [← h₂, hinv]
    exact T.2
  · rw [Ring.inverse_non_unit _ hu]
    exact G.zero_mem_lie

end RelativeAverage

namespace MultiscaleAverages

variable {h m k : ℕ} {G : GaugeGroup N}

/-- **The composite lift is real**, where the lifts of the faces are, along a family `P` of bonds of the levels which contains, with a bond, the bonds of the face between its blocks. -/
theorem compLift_mem_lie (hG : G.LieInput) {U : Config N (nn h m k 0)} {P : ∀ l, Fin 4 → Site (nn h m k l) → Prop} : ∀ {j : ℕ}, j ≤ k →
    (∀ l < j, ∀ κ y, P (l + 1) κ y → ∀ z, Bm (up h m k l y) h z → Bm (up h m k l (y + unit _ κ)) h (z + unit _ κ) → P l κ z) →
    (∀ l < j, ∀ κ y, P (l + 1) κ y → ∀ Z ∈ G.lie, ∀ ν z, faceLift (Mpow h m k (fun _ ↦ True) logM U l) (up h m k l y) κ h Z ν z ∈ G.lie) →
    ∀ {C : Form1 N (nn h m k j)}, (∀ κ y, C κ y ≠ 0 → P j κ y) → (∀ κ y, C κ y ∈ G.lie) → ∀ κ z, compLift h m k U j C κ z ∈ G.lie
  | 0, _, _, _, _, _, hC => hC
  | j + 1, hj, hP, hQ, C, hC, hCl => by
    refine compLift_mem_lie hG (j := j) (by omega) (fun l hl ↦ hP l (by omega)) (fun l hl ↦ hQ l (by omega)) (C := stepLift h m k j (Mpow h m k (fun _ ↦ True) logM U j) C) (fun κ y hy ↦ ?_) fun κ y ↦ ?_
    · obtain ⟨y', h0, hm, hp⟩ : ∃ y', C κ y' ≠ 0 ∧ Bm (up h m k j y') h y ∧ Bm (up h m k j (y' + unit _ κ)) h (y + unit _ κ) := exists_of_stepLift_apply_ne_zero (by omega) hy
      exact hP j (by omega) κ y' (hC κ y' h0) y hm hp
    · rw [stepLift_apply, Finset.sum_apply, Finset.sum_apply]
      refine hG.sum_mem _ fun κ' _ ↦ ?_
      rw [Finset.sum_apply, Finset.sum_apply]
      refine hG.sum_mem _ fun y' _ ↦ ?_
      by_cases h0 : C κ' y' = 0
      · rw [h0, map_zero]
        exact G.zero_mem_lie
      · exact hQ j (by omega) κ' y' (hC κ' y' h0) _ (hCl κ' y') κ y

end MultiscaleAverages

namespace SequenceOperators

open MultiscaleAverages SequenceAverages RetainedUnit WalkLocal ConcretePairing PairConcrete BlockFormDirichlet RetainedVariational

variable [NeZero N] {G : GaugeGroup N}

/-- **The lift `I_c` and the average at `c` are real at real configurations** (Core, `def:chain-fields`, `eq:cut-source`, `lem:average-lift`), for `L ≥ 3` and a constant `a > 0` which depends on `L` and `G` only: at a configuration which on the bonds in and between the blocks of `c` has values in `G` and is `e^{iX}U`, for `U` and `X` in the setting of the lift with the constant `a`. Only these bonds are read. -/
theorem exists_bondLift_mem_lie (G : GaugeGroup N) [CompactSpace G.carrier] {L : ℕ} (hL : 3 ≤ L) :
    ∃ a > (0 : ℝ), ∀ (S : SeqDom), S.L = L → 2 ≤ S.mT → ∀ {W U : Config N (SequenceAverages.N0 S)} {X : Form1 N (SequenceAverages.N0 S)} {c : LBond S}, IsBondLiftSetting G a U X c →
      (∀ i x, (S.ef x, i) ∈ S.Bc c.1.1 c.1.2.1 c.1.2.2 → W i x = moveC U X i x) → (∀ i x, (S.ef x, i) ∈ S.Bc c.1.1 c.1.2.1 c.1.2.2 → W i x ∈ G.carrier) →
      (∀ Z ∈ G.lie, ∀ i x, bondLift S W c Z i x ∈ G.lie) ∧ ∀ A : Form1 N (SequenceAverages.N0 S), (∀ i x, A i x ∈ G.lie) → Qseq S (fun _ ↦ True) logM W A c ∈ G.lie := by
  classical
  have hG : G.LieInput := G.lieInput_of_compactSpace
  obtain ⟨h, hh, hLh⟩ : ∃ h, 1 ≤ h ∧ (L - 1) / 2 = h := ⟨_, by omega, rfl⟩
  obtain ⟨r, hr⟩ : ∃ r, G.IsLogRadius r := G.exists_isLogRadius
  obtain ⟨c₁, hc₁, K₁, hK₁, hloops⟩ := exists_loopsIn_moveC_of_regionBoundsOn G G.isClosed_mats hh
  choose c₃ hc₃ hray using QLie.rayLie_of_regular G G.isClosed_mats h
  obtain ⟨m₃, hm₃⟩ : ∃ m₃ : ℝ, m₃ = Finset.univ.inf' Finset.univ_nonempty c₃ := ⟨_, rfl⟩
  have hm₃' : 0 < m₃ := by rw [hm₃]; exact (Finset.lt_inf'_iff _).2 fun μ _ ↦ hc₃ μ
  have hm₃le (μ : Fin 4) : m₃ ≤ c₃ μ := by rw [hm₃]; exact Finset.inf'_le _ (Finset.mem_univ μ)
  obtain ⟨ε₂, hε₂⟩ : ∃ ε₂ : ℝ, ε₂ = min (1 / 4) m₃ := ⟨_, rfl⟩
  have hε₂' : 0 < ε₂ := by rw [hε₂]; exact lt_min (by norm_num) hm₃'
  have hε₂₁ : ε₂ ≤ 1 / 4 := by rw [hε₂]; exact min_le_left _ _
  have hε₂₃ : ε₂ ≤ m₃ := by rw [hε₂]; exact min_le_right _ _
  obtain ⟨ε, hε, hval⟩ := exists_Mpow_moveC_eq_on_boxBond_lieC G G.isClosed_mats hh hε₂'
  obtain ⟨ρ, hρ⟩ : ∃ ρ : ℝ, ρ = (2 ^ 14 * 4 ^ (2 * h + 1))⁻¹ := ⟨_, rfl⟩
  have hρ₀ : 0 < ρ := by rw [hρ]; positivity
  obtain ⟨c₂, hc₂, hrad⟩ := Real.exists_pos_forall_exp_mul_sub_one_le hK₁ hρ₀
  obtain ⟨e, he_def⟩ : ∃ e : ℝ, e = min (min (min c₁ ε) (c₂ / 2)) (min (r / 2) (1 / 4)) := ⟨_, rfl⟩
  have he : 0 < e := by rw [he_def]; exact lt_min (lt_min (lt_min hc₁ hε) (half_pos hc₂)) (lt_min (half_pos hr.pos) (by norm_num))
  have he₁ : e ≤ c₁ := by rw [he_def]; exact ((min_le_left _ _).trans (min_le_left _ _)).trans (min_le_left _ _)
  have he₂ : e ≤ ε := by rw [he_def]; exact ((min_le_left _ _).trans (min_le_left _ _)).trans (min_le_right _ _)
  have he₃ : e ≤ c₂ / 2 := by rw [he_def]; exact (min_le_left _ _).trans (min_le_right _ _)
  have he₄ : e ≤ r / 2 := by rw [he_def]; exact (min_le_right _ _).trans (min_le_left _ _)
  have he₅ : e ≤ 1 / 4 := by rw [he_def]; exact (min_le_right _ _).trans (min_le_right _ _)
  have hlog2 : (1 : ℝ) / 4 < Real.log 2 := by linarith only [Real.log_two_gt_d9]
  have hL₀ : (0 : ℝ) < (L : ℝ) ^ 2 := pow_pos (Nat.cast_pos.2 (by omega)) 2
  refine ⟨e / (L : ℝ) ^ 2, div_pos he hL₀, fun S hSL hmT W U X c hc hW hWG ↦ ?_⟩
  obtain rfl : hS S = h := by rw [hS, hSL, hLh]
  subst hSL
  have hae : e / (S.L : ℝ) ^ 2 ≤ e := div_le_self he.le (one_le_pow₀ (Nat.one_le_cast.2 S.Lpos))
  have hn : ∀ l, 4 * hS S + 4 ≤ nn (hS S) S.mT S.k l := nn_ge_of S hL hmT
  -- a small exponent of a matrix of `G` lies in `𝔤`
  have hsmall {Y : Mat} (hY : ‖Y‖ ≤ e) (hYG : expU (Complex.I • Y) ∈ G.carrier) : Y ∈ G.lie := by
    have h₁ : ‖((expU (Complex.I • Y) : GLN) : Mat) - 1‖ ≤ r := (norm_expU_I_smul_sub_one_le_two_mul (hY.trans (he₅.trans (by norm_num)))).trans (by linarith only [hY, he₄])
    obtain ⟨A, hA, -, -, hA', -⟩ := hr.chart (expU (Complex.I • Y)) hYG h₁
    have h₂ : LogM ((expU (Complex.I • Y) : GLN) : Mat) = Complex.I • Y := LogM_exp (by rw [norm_smul, Complex.norm_I, one_mul]; exact (hY.trans he₅).trans_lt hlog2)
    have h₃ : Complex.I • Y = Complex.I • A := h₂.symm.trans hA'
    rw [smul_right_injective Mat Complex.I_ne_zero h₃]
    exact hA
  -- the exponent, which is zero off the bonds in and between the blocks of `c`, has values in `𝔤`
  obtain ⟨X', hX'⟩ : ∃ X' : Form1 N (SequenceAverages.N0 S), ∀ i x, X' i x = if (S.ef x, i) ∈ S.Bc c.1.1 c.1.2.1 c.1.2.2 then X i x else 0 := ⟨_, fun _ _ ↦ rfl⟩
  have hBc (i : Fin 4) (x : Site (SequenceAverages.N0 S)) (hx : (S.ef x, i) ∈ S.Bc c.1.1 c.1.2.1 c.1.2.2) : S.ef x ∈ S.blocks c.1.1 c.1.2.1 c.1.2.2 ∧ S.ef (x + unit _ i) ∈ S.blocks c.1.1 c.1.2.1 c.1.2.2 := by
    obtain ⟨h₁, h₂⟩ : S.ef x ∈ S.blocks c.1.1 c.1.2.1 c.1.2.2 ∧ S.bend 0 (S.ef x) i ∈ S.blocks c.1.1 c.1.2.1 c.1.2.2 := hx
    exact ⟨h₁, by rw [SFBounds.ef_add_unit]; exact h₂⟩
  have hXn (i : Fin 4) (x : Site (SequenceAverages.N0 S)) (hx : (S.ef x, i) ∈ S.Bc c.1.1 c.1.2.1 c.1.2.2) : ‖X i x‖ ≤ e := by
    have h₁ : (S.L : ℝ) ^ c.1.1 * ‖X i x‖ ≤ e / (S.L : ℝ) ^ 2 := hc.mul_norm_le i x (hBc i x hx).1 (hBc i x hx).2
    have h₂ : 1 * ‖X i x‖ ≤ (S.L : ℝ) ^ c.1.1 * ‖X i x‖ := mul_le_mul_of_nonneg_right (one_le_pow₀ (Nat.one_le_cast.2 S.Lpos)) (norm_nonneg _)
    linarith only [h₁, h₂, hae]
  have hXl (i : Fin 4) (x : Site (SequenceAverages.N0 S)) : X' i x ∈ G.lie := by
    rw [hX']
    split_ifs with hx
    · refine hsmall (hXn i x hx) ?_
      have h₁ : expU (Complex.I • X i x) = W i x * (U i x)⁻¹ := by rw [hW i x hx, moveC, mul_inv_cancel_right]
      rw [h₁]
      exact G.carrier.mul_mem (hWG i x hx) (G.carrier.inv_mem (hc.mem_carrier i x))
    · exact G.zero_mem_lie
  have hc' : IsBondLiftSetting G (e / (S.L : ℝ) ^ 2) U X' c :=
    { mem_carrier := hc.mem_carrier
      plaqBound := hc.plaqBound
      mul_norm_le := fun i x hx hx' ↦ by
        rw [hX']
        split_ifs
        · exact hc.mul_norm_le i x hx hx'
        · rw [norm_zero, mul_zero]
          exact (div_pos he hL₀).le }
  obtain ⟨W', hW'⟩ : ∃ W' : Config N (SequenceAverages.N0 S), W' = moveC U X' := ⟨_, rfl⟩
  have hWW' (i : Fin 4) (x : Site (SequenceAverages.N0 S)) (hx : (S.ef x, i) ∈ S.Bc c.1.1 c.1.2.1 c.1.2.2) : W i x = W' i x := by rw [hW', hW i x hx, moveC, moveC, hX', ite_eq_left hx]
  have hW'G (i : Fin 4) (x : Site (SequenceAverages.N0 S)) : W' i x ∈ G.carrier := by
    rw [hW', moveC]
    have h₁ : expU ((Complex.I * ((1 : ℝ) : ℂ)) • X' i x) ∈ G.carrier := (hXl i x).2 1
    rw [Complex.ofReal_one, mul_one] at h₁
    exact G.carrier.mul_mem h₁ (hc.mem_carrier i x)
  obtain ⟨Q, hQ⟩ : ∃ Q : Set (Site (SequenceAverages.N0 S)), Q = S.ef ⁻¹' S.blocks c.1.1 c.1.2.1 c.1.2.2 := ⟨_, rfl⟩
  have hY : IsBlockClosed c.1.1 (sitesWithBlocksIn S Q) := isBlockClosed_sitesWithBlocksIn S Q c.1.1
  -- the bounds on the bonds of the lower levels
  have hR : RegionBoundsOn S c.1.1 (sitesWithBlocksIn S Q) U X' e e := fun l hl b hb ↦ by
    obtain ⟨h₁, h₂⟩ := Form1.mem_bondsIn.1 hb
    rw [hQ] at h₁ h₂
    refine ⟨(hc'.plaqLeOnRegion (div_pos he hL₀).le hl h₁.2 h₂.2).mono (le_of_eq ?_), (hc'.normLeOnRegion (div_pos he hL₀).le hl h₁.2 h₂.2).mono ?_⟩
    · rw [div_mul_cancel₀ _ hL₀.ne']
    · exact mul_le_mul_of_nonneg_right hae (by positivity)
  have hlp := hloops rfl c.2.1 hc.mem_carrier he.le he₁ he.le he₁ hR
  rw [← hW'] at hlp
  have h1N : ‖(1 : Mat)‖ * ‖(1 : Mat)‖ ≤ 1 := (mul_le_mul (norm_one_mat_le (N := N)) (norm_one_mat_le (N := N)) (norm_nonneg _) zero_le_one).trans (mul_one (1 : ℝ)).le
  -- the averages on the two blocks of a bond of the lower levels, and their charts
  have hvals : ∀ l < c.1.1, ∀ b ∈ Form1.bondsIn (· ∈ sitesWithBlocksIn S Q (l + 1)), (∀ μ' ν' z, PlaqIn (boxR (up (hS S) S.mT S.k l b.2) (loD (hS S)) (hiD (hS S) b.1 b.1)) μ' ν' z → hs ((plaq (RetainedRegionalRegularAverages.chartLevels G (hS S) S.mT S.k U l) μ' ν' z : Mat) - 1) ≤ ε₂) ∧
      ∃ A' : Form1 N (nn (hS S) S.mT S.k l), (∀ ν z, A' ν z ∈ G.lieC) ∧ ∀ ν z, BoxBond (up (hS S) S.mT S.k l b.2) (hS S) b.1 ν z → Mpow (hS S) S.mT S.k (fun _ ↦ True) logM W' l ν z = moveC (RetainedRegionalRegularAverages.chartLevels G (hS S) S.mT S.k U l) A' ν z ∧ ‖A' ν z‖ ≤ ε₂ := by
    intro l hl b hb
    rw [hW']
    exact hval (hl.trans_le c.2.1) (fun i _ ↦ hn i) U hc.mem_carrier X' b.1 b.2 ((hR l hl b hb).1.mono (by gcongr)) ((hR l hl b hb).2.mono (by gcongr)) fun ρ x _ _ ↦ G.lie_subset_lieC (hXl ρ _)
  have hV₀ (l : ℕ) : IsGField G (RetainedRegionalRegularAverages.chartLevels G (hS S) S.mT S.k U l) := RetainedRegionalRegularAverages.chartLevels_real G.isClosed_mats _ _ _ U hc.mem_carrier l
  have hgood : ∀ l < c.1.1, ∀ b ∈ Form1.bondsIn (· ∈ sitesWithBlocksIn S Q (l + 1)), GoodAt (Mpow (hS S) S.mT S.k (fun _ ↦ True) logM W' l) (up (hS S) S.mT S.k l b.2) (hS S) ∧
      GoodAt (Mpow (hS S) S.mT S.k (fun _ ↦ True) logM W' l) (cPlus (up (hS S) S.mT S.k l b.2) b.1 (hS S)) (hS S) ∧ LoopsGood (Mpow (hS S) S.mT S.k (fun _ ↦ True) logM W' l) (up (hS S) S.mT S.k l b.2) b.1 (hS S) := by
    intro l hl b hb
    obtain ⟨-, A', -, hA'⟩ := hvals l hl b hb
    have h₁ := goodAt_gauge_of_loopsIn_of_le (u := fun _ ↦ (1 : GLN)) (K := 1) (by have := hn l; omega) hρ₀.le le_rfl (by rw [hρ, one_mul]; exact (mul_inv_cancel₀ (by positivity)).le)
      ((hlp l hl b hb).mono fun W hW ↦ hW.trans (hrad _ (by linarith only [he₃]))) (fun ν z hz ↦ ?_) (by rw [_root_.inv_one, Units.val_one]; exact h1N)
      (by rw [_root_.inv_one, Units.val_one]; exact h1N)
    · rwa [cfg_gauge_one] at h₁
    · obtain ⟨h₃, h₄⟩ := hA' ν z hz
      rw [h₃]
      exact WilsonLoop.norm_expU_mul_le_two (by rw [norm_smul, Complex.norm_I, one_mul]; exact h₄.trans hε₂₁) (hV₀ l ν z)
  have hQG : ∀ l ≤ c.1.1, ∀ b ∈ Form1.bondsIn (· ∈ sitesWithBlocksIn S Q l), SFCov.QGood1 (hS S) S.mT S.k W' l b.1 b.2 := SFCov.QGood1_of_isBlockClosed c.2.1 hY hgood
  have hcQ : (c.1.2.2, crd S c.1.1 c.1.2.1) ∈ Form1.bondsIn (· ∈ sitesWithBlocksIn S Q c.1.1) := by rw [hQ]; exact crd_mem_bondsIn_sitesWithBlocksIn c
  -- on the two blocks of such a bond the averages are `e^{iA'}V₀` with `A'` in `𝔤`
  have hreal : ∀ l < c.1.1, ∀ b ∈ Form1.bondsIn (· ∈ sitesWithBlocksIn S Q (l + 1)), ∃ V' : Config N (nn (hS S) S.mT S.k l), (∀ ν z, V' ν z ∈ G.carrier) ∧
      (∀ ν z, BoxBond (up (hS S) S.mT S.k l b.2) (hS S) b.1 ν z → Mpow (hS S) S.mT S.k (fun _ ↦ True) logM W' l ν z = V' ν z) ∧ QLie.RayLie G V' (up (hS S) S.mT S.k l b.2) b.1 (hS S) ∧
        QLie.RayLie G (Mpow (hS S) S.mT S.k (fun _ ↦ True) logM W' l) (up (hS S) S.mT S.k l b.2) b.1 (hS S) := by
    intro l hl b hb
    obtain ⟨hp, A', hA'l, hA'⟩ := hvals l hl b hb
    have hq : SFCov.QGood1 (hS S) S.mT S.k W' (l + 1) b.1 b.2 := hQG (l + 1) hl b hb
    have hA'G (ν : Fin 4) (z : Site (nn (hS S) S.mT S.k l)) (hz : BoxBond (up (hS S) S.mT S.k l b.2) (hS S) b.1 ν z) : A' ν z ∈ G.lie := by
      refine GaugeGroup.mem_lie_of_mem_lieC_of_conjTranspose_eq (hA'l ν z) ?_
      have h₁ : ((Mpow (hS S) S.mT S.k (fun _ ↦ True) logM W' l ν z : GLN) : Mat) ∈ Matrix.unitaryGroup (Fin N) ℂ :=
        WilsonLoop.Mpow_mem_unitaryGroup (fun μ z ↦ G.unitary _ (hW'G μ z)) (fun l _ ↦ hn l) l (hl.le.trans c.2.1) ν z (hq.2.2.2 ν z hz)
      have h₂ : expU (Complex.I • A' ν z) = Mpow (hS S) S.mT S.k (fun _ ↦ True) logM W' l ν z * (RetainedRegionalRegularAverages.chartLevels G (hS S) S.mT S.k U l ν z)⁻¹ := by rw [(hA' ν z hz).1, moveC, mul_inv_cancel_right]
      have h₃ : ((expU (Complex.I • A' ν z) : GLN) : Mat) ∈ Matrix.unitaryGroup (Fin N) ℂ := by
        rw [h₂, Units.val_mul]
        exact mul_mem h₁ (G.unitary _ (G.carrier.inv_mem (hV₀ l ν z)))
      have h₄ : ‖A' ν z‖ ≤ 1 / 4 := (hA' ν z hz).2.trans hε₂₁
      have h₅ : ‖((expU (Complex.I • A' ν z) : GLN) : Mat) - 1‖ < 1 := (norm_expU_I_smul_sub_one_le_two_mul (h₄.trans (by norm_num))).trans_lt (by linarith only [h₄])
      have h₆ : IsSelfAdjoint ((-Complex.I) • LogM ((expU (Complex.I • A' ν z) : GLN) : Mat)) := isSelfAdjoint_neg_I_smul_logM h₃ h₅
      rw [WilsonLoop.neg_I_smul_LogM_expU (h₄.trans_lt hlog2)] at h₆
      exact h₆
    obtain ⟨A'', hA''⟩ : ∃ A'' : Form1 N (nn (hS S) S.mT S.k l), ∀ ν z, A'' ν z = if BoxBond (up (hS S) S.mT S.k l b.2) (hS S) b.1 ν z then A' ν z else 0 := ⟨_, fun _ _ ↦ rfl⟩
    have hA''G (ν : Fin 4) (z : Site (nn (hS S) S.mT S.k l)) : A'' ν z ∈ G.lie := by
      rw [hA'']
      split_ifs with hz
      · exact hA'G ν z hz
      · exact G.zero_mem_lie
    have hVV (ν : Fin 4) (z : Site (nn (hS S) S.mT S.k l)) (hz : BoxBond (up (hS S) S.mT S.k l b.2) (hS S) b.1 ν z) : Mpow (hS S) S.mT S.k (fun _ ↦ True) logM W' l ν z = moveC (RetainedRegionalRegularAverages.chartLevels G (hS S) S.mT S.k U l) A'' ν z := by
      rw [(hA' ν z hz).1, moveC, moveC, hA'', ite_eq_left hz]
    have hrayV (V : Config N (nn (hS S) S.mT S.k l)) (hV : ∀ ν z, BoxBond (up (hS S) S.mT S.k l b.2) (hS S) b.1 ν z → V ν z = moveC (RetainedRegionalRegularAverages.chartLevels G (hS S) S.mT S.k U l) A'' ν z) : QLie.RayLie G V (up (hS S) S.mT S.k l b.2) b.1 (hS S) :=
      hray b.1 (RetainedRegionalRegularAverages.chartLevels G (hS S) S.mT S.k U l) (hV₀ l) (hn l) (up (hS S) S.mT S.k l b.2) ε₂ ε₂ hε₂'.le hε₂'.le (hε₂₃.trans (hm₃le b.1)) (hε₂₃.trans (hm₃le b.1)) hp A'' hA''G
        (fun ν z hz ↦ by rw [hA'', ite_eq_left hz]; exact (hA' ν z hz).2) V fun ν z hz hz' ↦ hV ν z ⟨hz, hz'⟩
    refine ⟨moveC (RetainedRegionalRegularAverages.chartLevels G (hS S) S.mT S.k U l) A'', fun ν z ↦ ?_, hVV, hrayV _ fun _ _ _ ↦ rfl, hrayV _ hVV⟩
    have h₁ : expU ((Complex.I * ((1 : ℝ) : ℂ)) • A'' ν z) ∈ G.carrier := (hA''G ν z).2 1
    rw [Complex.ofReal_one, mul_one] at h₁
    exact G.carrier.mul_mem h₁ (hV₀ l ν z)
  have hQL : ∀ l ≤ c.1.1, ∀ b ∈ Form1.bondsIn (· ∈ sitesWithBlocksIn S Q l), QLie.QGoodLie G (hS S) S.mT S.k W' l b.1 b.2 := by
    intro l
    induction l with
    | zero => exact fun _ _ _ ↦ trivial
    | succ l ih =>
      intro hl b hb
      obtain ⟨-, -, -, -, h₂⟩ := hreal l hl b hb
      refine ⟨h₂, fun ρ z hz hz' ↦ ih (by omega) (ρ, z) ?_⟩
      obtain ⟨h₃, h₄⟩ := Form1.mem_bondsIn.1 hb
      have h₅ (w : Site (nn (hS S) S.mT S.k l)) (hw : InBoxB (up (hS S) S.mT S.k l b.2) (hS S) b.1 w) : w ∈ sitesWithBlocksIn S Q l := by
        rcases hw with hw | hw
        · exact hY l hl b.2 h₃ (BlockHolonomies.mem_regB_of_bm hw)
        · exact hY l hl (b.2 + unit _ b.1) h₄ (BlockHolonomies.mem_regB_of_bm ((bp_up_iff (Nat.lt_of_succ_le (hl.trans c.2.1))).1 hw))
      exact Form1.mem_bondsIn.2 ⟨h₅ z hz, h₅ _ hz'⟩
  refine ⟨fun Z hZ i x ↦ ?_, fun A hA ↦ ?_⟩
  · rw [bondLift_congr (U := W) (U' := W') fun i x hx ↦ hWW' i x hx]
    refine compLift_mem_lie (P := IsFaceBond S c) hG c.2.1 (fun l hl κ y hy z hz hz' ↦ hy.of_bm hl hz hz') (fun l hl κ y hy Z' hZ' ν z ↦ ?_) (fun κ y hy ↦ isFaceBond_of_bondSingle_ne_zero (Z := Z) c hy) (fun κ y ↦ ?_) i x
    · have hlk : l < S.k := hl.trans_le c.2.1
      have hb : (κ, y) ∈ Form1.bondsIn (· ∈ sitesWithBlocksIn S Q (l + 1)) := by
        rw [hQ]
        exact Form1.mem_bondsIn.2 ⟨⟨hlk, hy.blockN_subset_blocks.1⟩, hlk, hy.blockN_subset_blocks.2⟩
      obtain ⟨hg₁, hg₂, hl₁⟩ := hgood l hl (κ, y) hb
      obtain ⟨V', hV'G, hV', hrayV', -⟩ := hreal l hl (κ, y) hb
      have h42 : 4 * hS S + 2 ≤ nn (hS S) S.mT S.k l := by have := hn l; omega
      rw [faceLift_congr h42 hV']
      have h₁ : GoodAt V' (up (hS S) S.mT S.k l y) (hS S) := (goodAt_local h42 fun ν z hz hz' ↦ hV' ν z ⟨Or.inl hz, Or.inl hz'⟩).1 hg₁
      have h₂ : GoodAt V' (cPlus (up (hS S) S.mT S.k l y) κ (hS S)) (hS S) := (goodAt_local h42 fun ν z hz hz' ↦ hV' ν z ⟨Or.inr (bp_of_bm_plus h42 hz), Or.inr (bp_of_bm_plus h42 hz')⟩).1 hg₂
      have h₃ : LoopsGood V' (up (hS S) S.mT S.k l y) κ (hS S) := (loopsGood_local h42 fun ν z hz hz' ↦ hV' ν z ⟨hz, hz'⟩).1 hl₁
      exact faceLift_mem_lie hG G.isClosed_mats h42 hV'G h₁ h₂ h₃ hrayV' hZ' ν z
    · rw [bondSingle_apply, Pi.single_apply]
      split_ifs
      · rw [Pi.single_apply]
        split_ifs
        exacts [hZ, G.zero_mem_lie]
      · exact G.zero_mem_lie
  · rw [Qseq_congr_config_Bc A c fun i x hx ↦ hWW' i x hx, SequenceAverages.Qseq_apply]
    exact QLie.Qcomp_mem_lie hG G.isClosed_mats W' hA c.1.1 c.2.1 c.1.2.2 (crd S c.1.1 c.1.2.1) (hQL c.1.1 le_rfl _ hcQ)

/-- **The adjoint `I_c^*J` is real** (Core, `eq:cut-source`), where the lift `I_c` and the form are, on the bonds in and between the blocks of `c`. -/
theorem bondLiftAdjoint_mem_lie {S : SeqDom} (hG : G.LieInput) {W : Config N (SequenceAverages.N0 S)} {J : Form1 N (SequenceAverages.N0 S)} {c : LBond S} (hI : ∀ Z ∈ G.lie, ∀ i x, bondLift S W c Z i x ∈ G.lie)
    (hJ : ∀ i x, (S.ef x, i) ∈ S.Bc c.1.1 c.1.2.1 c.1.2.2 → J i x ∈ G.lie) : bondLiftAdjoint hG W J c ∈ G.lie := by
  classical
  obtain ⟨J', hJ'⟩ : ∃ J' : Form1 N (SequenceAverages.N0 S), ∀ i x, J' i x = if (S.ef x, i) ∈ S.Bc c.1.1 c.1.2.1 c.1.2.2 then J i x else 0 := ⟨_, fun _ _ ↦ rfl⟩
  have hJl (i : Fin 4) (x : Site (SequenceAverages.N0 S)) : J' i x ∈ G.lie := by
    rw [hJ']
    split_ifs with hx
    · exact hJ i x hx
    · exact G.zero_mem_lie
  rw [bondLiftAdjoint_congr hG (U := W) (U' := W) (J := J) (J' := J') (c := c) (fun _ _ _ ↦ rfl) fun i x hx ↦ by rw [hJ', ite_eq_left hx]]
  obtain ⟨A, hA, B, hB, hAB⟩ : ∃ A ∈ G.lie, ∃ B ∈ G.lie, bondLiftAdjoint hG W J' c = A + Complex.I • B := bondLiftAdjoint_mem_lieC hG J' c
  have hac : 0 < c.ac ^ 4 := pow_pos (LBond.ac_pos c) 4
  -- the pairing with `B` is real
  have h₁ : (pairForm1 (aC S) J' (bondLift S W c B)).im = 0 := by
    rw [pairForm1_apply', Complex.im_sum]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    simp only [aC, ← Complex.ofReal_pow]
    exact wpair_real _ _ _ (fun x ↦ (hJl i x).1) fun x ↦ (hI B hB i x).1
  rw [pairForm1_bondLift hG J' c (G.lie_subset_lieC hB), hAB, Complex.im_ofReal_mul] at h₁
  have h₂ : (ntr ((A + Complex.I • B) * B)).im = 0 := (mul_eq_zero.1 h₁).resolve_left hac.ne'
  have h₃ : ntr ((A + Complex.I • B) * B) = ntr (A * B) + Complex.I * ntr (B * B) := by
    simp only [ntr, add_mul, smul_mul_assoc, Matrix.trace_add, Matrix.trace_smul, smul_eq_mul]
    ring
  rw [h₃, Complex.add_im, SFBounds.ntr_herm_im hA.1 hB.1, Complex.I_mul_im, zero_add] at h₂
  have h₄ : hs2 B = 0 := by rw [hs2, hB.1]; exact h₂
  have h₅ : B = 0 := WalkFamilies.eq_zero_of_hs2_eq_zero h₄
  rw [hAB, h₅, smul_zero, add_zero]
  exact hA

end SequenceOperators

end CoreLean

end
