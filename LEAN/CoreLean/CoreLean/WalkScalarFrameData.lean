module

public import CoreLean.WalkScalarFrame
public import CoreLean.WalkScalarDirichletUniformData
public import CoreLean.WalkWideDomain

@[expose] public section

/-! # The frame of a cube of a walk carries the data of the walk bounds

The bounds of `thm:walks` for `G'` are proved (`scalar_dirichlet_walk_holder_bounds`, …) at configurations with
`RetainedScalarWalkData`: the clipped frames of all the cubes, the transports along short paths, and the sizes of the
sequence. The frame `V = e^{iA}U₀` of a cube (`frame_of_smallCfg`) has these data: its field `A` vanishes off `□̃⁶` and
is small at the scale `j` of `□` there, where the scales of the points are at most `j + 1`.

* `truncD_univ`: on the torus as the Dirichlet domain the truncation is the identity;
* `frame_regCov`: `RegCovFieldOn` for the field of the frame with `27L²(α + α₁)`;
* `frame_walk_data`: the frame agrees with the configuration on `□̃⁵` and has `RetainedScalarWalkData` with the
  strength `18L²·27L⁴(α + α₁)`. -/

namespace CoreLean.WalkFamilies

open Lattices SeqDom SequenceAverages WalkBridge WalkLocal PartitionUnity SFBounds
open scoped Matrix.Norms.L2Operator

variable {N : ℕ} [NeZero N] {S : SeqDom}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

omit [NeZero N] in
/-- On the torus as the Dirichlet domain the truncation is the identity. -/
lemma truncD_univ (A : Form1 N (SequenceAverages.N0 S)) :
    truncD S (S.ef ⁻¹' (Set.univ : Set (Tor (ellT S.L S.mT)))) A = A := by
  funext μ x
  have hx : x ∈ nearD S (S.ef ⁻¹' (Set.univ : Set (Tor (ellT S.L S.mT)))) :=
    ⟨x, Set.mem_univ _, by rw [Blocks.dinf_comm]; simp [dinf_self'' S]⟩
  simp only [truncD, hx, ite_true]

omit [NeZero N] in
/-- **The field of the frame is regular at the scales of the points**: `A` vanishes off `□̃⁶`, where the scales are at
most `j + 1`, so the bounds at the scale `j` of `□` give `RegCovFieldOn` with `27L²(α + α₁)`. -/
lemma frame_regCov {hM : 12 ≤ S.L ^ S.mM} {hR : 12 * S.L ≤ S.R} (q : (WalkBridge.toScales S hM hR).Idx)
    (hq : (WalkBridge.toDomains S hM hR).InD q) (E : Set (Site (SequenceAverages.N0 S)))
    {U₀ : Config N (SequenceAverages.N0 S)} {A : Form1 N (SequenceAverages.N0 S)} {c : ℝ} (hc : 0 ≤ c)
    (hval : ∀ μ x, (S.L : ℝ) ^ (q.1 : ℕ) * ‖A μ x‖ ≤ 9 * c)
    (hdiff : ∀ μ ν x, ((S.L : ℝ) ^ (q.1 : ℕ)) ^ 2 * ‖Ad (U₀ μ x) (A ν (x + unit _ μ)) - A ν x‖ ≤ 27 * c)
    (hsupp : ∀ μ x, x ∉ tcube S q.1 (cubeC hM hR (q := q)) 6 → A μ x = 0) :
    RegCovFieldOn S E U₀ A (27 * (S.L : ℝ) ^ 2 * c) := by
  have hL1 : (1 : ℝ) ≤ S.L := by exact_mod_cast S.Lpos
  have hs := sM_pos (S := S) q.1
  -- the scales near the cube
  have hsc : ∀ x, dist (S.ef x) (cubeC hM hR (q := q)) ≤ 7 * sM S q.1 + a0 S →
      S.toDomSeq.sc x ≤ (q.1 : ℕ) + 1 := by
    intro x hx
    have ha4 : a0 S ≤ sM S q.1 := by
      have hsa : sM S q.1 = ((S.L ^ S.mM : ℕ) : ℝ) * (S.L : ℝ) ^ (q.1 : ℕ) * a0 S := by
        simp only [sM, sp, a0]; ring
      have hM1 : (1 : ℝ) ≤ ((S.L ^ S.mM : ℕ) : ℝ) := by exact_mod_cast Nat.one_le_pow _ _ S.Lpos
      have hLj : (1 : ℝ) ≤ (S.L : ℝ) ^ (q.1 : ℕ) := one_le_pow₀ hL1
      have ha := a0_pos S
      rw [hsa]; nlinarith [mul_le_mul hM1 hLj zero_le_one (by positivity)]
    exact WalkLocal.sc_le_of_near hM hR hq (by linarith)
  have hin : ∀ x, x ∈ tcube S q.1 (cubeC hM hR (q := q)) 6 → dist (S.ef x) (cubeC hM hR (q := q)) ≤ 7 * sM S q.1 := by
    intro x hx
    have h : dist (S.ef x) _ ≤ ((6 : ℕ) + 1 : ℝ) * sM S q.1 := hx
    push_cast at h; linarith
  have hpow : ∀ i x, S.ef x ∈ S.Ω i → dist (S.ef x) (cubeC hM hR (q := q)) ≤ 7 * sM S q.1 + a0 S →
      (S.L : ℝ) ^ i ≤ (S.L : ℝ) * (S.L : ℝ) ^ (q.1 : ℕ) := by
    intro i x hi hx
    have h1 : i ≤ S.toDomSeq.sc x := ((S.toDomSeq).mem_iff x i).1 (S.mem_toDomSeq_Ω.2 hi)
    rw [← pow_succ']
    exact pow_le_pow_right₀ hL1 (by have := hsc x hx; omega)
  constructor
  · intro i μ x _ hi _
    by_cases h : A μ x = 0
    · rw [h, norm_zero, mul_zero]; positivity
    · have hx : x ∈ tcube S q.1 (cubeC hM hR (q := q)) 6 := by by_contra hn; exact h (hsupp μ x hn)
      have hp := hpow i x hi (by linarith [hin x hx, a0_pos S])
      calc (S.L : ℝ) ^ i * ‖A μ x‖ ≤ ((S.L : ℝ) * (S.L : ℝ) ^ (q.1 : ℕ)) * ‖A μ x‖ :=
            mul_le_mul_of_nonneg_right hp (norm_nonneg _)
        _ = (S.L : ℝ) * ((S.L : ℝ) ^ (q.1 : ℕ) * ‖A μ x‖) := by ring
        _ ≤ (S.L : ℝ) * (9 * c) := mul_le_mul_of_nonneg_left (hval μ x) (by positivity)
        _ ≤ 27 * (S.L : ℝ) ^ 2 * c := by
            have hLL : (S.L : ℝ) ≤ (S.L : ℝ) ^ 2 := by nlinarith
            nlinarith [mul_le_mul_of_nonneg_right hLL hc]
  · intro i μ ν x _ _ hi _ _ _
    by_cases h : A ν (x + unit _ μ) = 0 ∧ A ν x = 0
    · rw [h.1, h.2]; simp [Ad]; positivity
    · have hnear : dist (S.ef x) (cubeC hM hR (q := q)) ≤ 7 * sM S q.1 + a0 S := by
        by_cases h0 : A ν x = 0
        · have h1 : A ν (x + unit _ μ) ≠ 0 := fun h1 => h ⟨h1, h0⟩
          have hx : x + unit _ μ ∈ tcube S q.1 (cubeC hM hR (q := q)) 6 := by
            by_contra hn; exact h1 (hsupp ν _ hn)
          have hd : dist (S.ef x) (cubeC hM hR (q := q)) ≤ dist (S.ef (x + unit _ μ)) (cubeC hM hR (q := q)) + a0 S :=
            (dist_triangle _ (S.ef (x + unit _ μ)) _).trans (by rw [dist_comm]; linarith [dist_ef_add_unit x μ])
          linarith [hin _ hx]
        · have hx : x ∈ tcube S q.1 (cubeC hM hR (q := q)) 6 := by by_contra hn; exact h0 (hsupp ν x hn)
          linarith [hin x hx, a0_pos S]
      have hp := hpow i x hi hnear
      have hp2 : ((S.L : ℝ) ^ i) ^ 2 ≤ (S.L : ℝ) ^ 2 * ((S.L : ℝ) ^ (q.1 : ℕ)) ^ 2 := by
        calc ((S.L : ℝ) ^ i) ^ 2 ≤ ((S.L : ℝ) * (S.L : ℝ) ^ (q.1 : ℕ)) ^ 2 := pow_le_pow_left₀ (by positivity) hp 2
          _ = _ := by ring
      calc ((S.L : ℝ) ^ i) ^ 2 * ‖Ad (U₀ μ x) (A ν (x + unit _ μ)) - A ν x‖ ≤
            ((S.L : ℝ) ^ 2 * ((S.L : ℝ) ^ (q.1 : ℕ)) ^ 2) * ‖Ad (U₀ μ x) (A ν (x + unit _ μ)) - A ν x‖ :=
            mul_le_mul_of_nonneg_right hp2 (norm_nonneg _)
        _ = (S.L : ℝ) ^ 2 * (((S.L : ℝ) ^ (q.1 : ℕ)) ^ 2 * ‖Ad (U₀ μ x) (A ν (x + unit _ μ)) - A ν x‖) := by ring
        _ ≤ (S.L : ℝ) ^ 2 * (27 * c) := mul_le_mul_of_nonneg_left (hdiff μ ν x) (by positivity)
        _ = _ := by ring

/-- **The frame of a cube of a walk carries the data of the walk bounds**: for a configuration small on `□̃⁹` (in the
sense of `𝔔_w`) with `864L⁶(α + α₁) ≤ 1` and `486L⁶(α + α₁) ≤ a`, the frame `V` of `frame_of_smallCfg` agrees with it
on `□̃⁵` and has `RetainedScalarWalkData` with the strength `18L²·27L⁴(α + α₁)`: the clipped frames of all the cubes
(`clipped_scalar_frame_and_bonds`, `clipped_cube_data_of_agree`), the transports (`retained_walk_transports_truncD`,
`retained_vector_hs_transport_truncD`, the field being regular at the scales of the points, `frame_regCov`), and the
sizes of the sequence; and the transports along all the paths of length at most `L^{j(y)}` starting or ending in
`Δ̃(y)` move no matrix by more than the factor `2`. -/
theorem frame_walk_data (G : GaugeGroup N) (hGc : IsClosed G.mats) (hG : G.LieInput)
    (hconn : IsConnected (G.carrier : Set (Matrix (Fin N) (Fin N) ℂ)ˣ)) (L : ℕ) (hL : 3 ≤ L) :
    ∃ m₀ : ℕ, 2 ≤ m₀ ∧ ∃ a : ℝ, 0 < a ∧
      ∀ S : SeqDom, S.L = L → ∀ (hM : 12 ≤ S.L ^ S.mM) (hR : 12 * S.L ≤ S.R)
        {e m' : ℕ} (hme : m' + 1 ≤ e) (heM : e + 1 ≤ S.mM), 2 ≤ e → m₀ ≤ m' →
        21 * L ≤ S.L ^ (e - m') → 10 * S.L ^ S.mM < S.L ^ S.mT →
        21 * (S.L : ℝ) * (S.L : ℝ) ^ S.mM ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ) →
        S.toContSeq.r1 (3 / 8) (dsf0 S) ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ) →
        ∀ {ΩD : Set (Tor (ellT S.L S.mT))} (hD : GridDirichlet S hM hR ΩD) [Fact (WideDom S (S.ef ⁻¹' ΩD))]
          (q : (WalkBridge.toScales S hM hR).Idx), (WalkBridge.toDomains S hM hR).InD q →
        ∀ (U : Config N (SequenceAverages.N0 S)) {α α₁ : ℝ}, 0 ≤ α → 0 ≤ α₁ →
          864 * (S.L : ℝ) ^ 6 * (α + α₁) ≤ 1 → 486 * (S.L : ℝ) ^ 6 * (α + α₁) ≤ a →
          smallCfg G q.1 (enl q 9) U α α₁ →
          ∃ V : Config N (SequenceAverages.N0 S),
            (∀ μ x, x ∈ tcube S q.1 (cubeC hM hR (q := q)) 5 →
              x + unit _ μ ∈ tcube S q.1 (cubeC hM hR (q := q)) 5 → V μ x = U μ x) ∧
            RetainedScalarWalkData S hM hR hme heM hD V (18 * (S.L : ℝ) ^ 2 * (0 + 27 * (S.L : ℝ) ^ 4 * (α + α₁))) ∧
            ∀ y : Bp S, VectorBlockTransports S V y 2 := by
  obtain ⟨m₀, hm₀, a, ha, hF⟩ := clipped_scalar_frame_and_bonds G hGc hG hconn L hL
  refine ⟨m₀, hm₀, a, ha, ?_⟩
  intro S hSL hM hR e m' hme heM he hm hRe hTor hRM21 hsumRM ΩD hD hW q hq U α α₁ hα hα₁ hc1 hca hU
  have hL1 : (1 : ℝ) ≤ S.L := by exact_mod_cast S.Lpos
  have hL3 : (3 : ℝ) ≤ S.L := by exact_mod_cast S.three_le_L
  set c := α + α₁ with hc_def
  have hc0 : 0 ≤ c := add_nonneg hα hα₁
  have hL6 : (1 : ℝ) ≤ (S.L : ℝ) ^ 6 := one_le_pow₀ hL1
  have hL4 : (S.L : ℝ) ^ 4 ≤ (S.L : ℝ) ^ 6 := pow_le_pow_right₀ hL1 (by norm_num)
  have hL2 : (S.L : ℝ) ^ 2 ≤ (S.L : ℝ) ^ 4 := pow_le_pow_right₀ hL1 (by norm_num)
  have hL1' : (S.L : ℝ) ≤ (S.L : ℝ) ^ 2 := by nlinarith
  have hc32 : c ≤ 1 / 32 := by nlinarith [mul_le_mul_of_nonneg_right hL6 hc0]
  have hM4 : 4 ≤ S.L ^ S.mM := by omega
  obtain ⟨V, hVU, hsm, ⟨U₀, A, hU₀, hAc, hVA, hval, hdiff, hsupp⟩, hb⟩ :=
    frame_of_smallCfg G hG hM4 q hα hα₁ hc32 hU
  refine ⟨V, hVU, ?_⟩
  have hwide : WideDom S (S.ef ⁻¹' (Set.univ : Set (Tor (ellT S.L S.mT)))) := fun _ _ _ _ => Set.mem_univ _
  set α₁' := 27 * (S.L : ℝ) ^ 4 * c with hα₁'
  have hα₁'0 : 0 ≤ α₁' := by positivity
  have hsum1 : 0 + α₁' ≤ 1 / 32 := by
    rw [zero_add, hα₁']; nlinarith [mul_le_mul_of_nonneg_right hL4 hc0]
  have hsa : 18 * (S.L : ℝ) ^ 2 * (0 + α₁') ≤ a := by
    rw [zero_add, hα₁']
    have : 18 * (S.L : ℝ) ^ 2 * (27 * (S.L : ℝ) ^ 4 * c) = 486 * (S.L : ℝ) ^ 6 * c := by ring
    rw [this]; exact hca
  -- the regularity of the field and the configuration in the form `e^{iA}U₀`
  set αr := 27 * (S.L : ℝ) ^ 2 * c with hαr
  have hReg : RegCovFieldOn S (nearD S (S.ef ⁻¹' (Set.univ : Set (Tor (ellT S.L S.mT))))) U₀ A αr :=
    frame_regCov q hq _ hc0 hval hdiff hsupp
  have hαr0 : 0 ≤ αr := by positivity
  have hαr32 : αr ≤ 1 / 32 := by
    rw [hαr]; nlinarith [mul_le_mul_of_nonneg_right (hL2.trans hL4) hc0]
  have hαrL : 32 * (S.L : ℝ) * αr ≤ 1 := by
    rw [hαr]
    have hL3' : (S.L : ℝ) ^ 3 ≤ (S.L : ℝ) ^ 6 := pow_le_pow_right₀ hL1 (by norm_num)
    have e : 32 * (S.L : ℝ) * (27 * (S.L : ℝ) ^ 2 * c) = 864 * (S.L : ℝ) ^ 3 * c := by ring
    rw [e]; nlinarith [mul_le_mul_of_nonneg_right hL3' hc0]
  have hVt : V = fun μ x => expU (Complex.I • truncD S (S.ef ⁻¹' (Set.univ : Set (Tor (ellT S.L S.mT)))) A μ x) *
      U₀ μ x := by
    funext μ x; rw [truncD_univ]; exact hVA μ x
  -- the field is regular on the torus, so that the transports are bounded with the torus as the domain
  have hHS := retained_vector_hs_transport_truncD S G hwide U₀ hU₀ A hαr0 hαr32 hReg V hVt
  have hM' : 1 ≤ (S.L : ℝ) ^ S.mM := one_le_pow₀ hL1
  have hRM₃ : 3 * (S.L : ℝ) ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ) :=
    le_trans (by nlinarith) hRM21
  have hPath := (retained_walk_transports_truncD G hM hR hme heM (Or.inl rfl) hwide hRM₃
    (by simpa only [hSL] using hRe) U₀ hU₀ A hαr0 hαrL hReg).1
  have hPath' : ∀ y : Bp S, VectorBlockTransports S V y 2 := by
    rw [hVt]; exact hPath
  have hPosTor : 0 < S.mT := by
    by_contra! hz
    have heq : S.mT = 0 := by omega
    rw [heq, pow_zero] at hTor
    have hnum : 1 ≤ S.L ^ S.mM := Nat.one_le_pow _ _ S.Lpos
    omega
  have hFine : 2 * S.L ^ S.k < SequenceAverages.N0 S := by
    rw [SequenceAverages.N0_eq]
    have hL2' := S.three_le_L
    exact Nat.mul_lt_mul_of_pos_left (Nat.pow_lt_pow_right (by omega) (by omega)) (by norm_num)
  refine ⟨⟨by positivity, ?_, ?_, ?_, fun μ x Z => (hHS μ x Z).1, ?_, ?_, ?_, hsumRM⟩, hPath'⟩
  · -- the strength
    rw [zero_add, hα₁']
    have : 18 * (S.L : ℝ) ^ 2 * (27 * (S.L : ℝ) ^ 4 * c) = 486 * (S.L : ℝ) ^ 6 * c := by ring
    rw [this]; nlinarith [mul_nonneg (by positivity : (0 : ℝ) ≤ (S.L : ℝ) ^ 6) hc0]
  · -- the cubes
    intro r hr
    have hr' := inD_of_inDdir S hM hR hD hr
    have hsr := hsm r hq hr'
    have hw := (clipped_cube_data_of_agree hM hR hme heM hD G hG hW.out he hr V V
      (fun _ _ _ => rfl) le_rfl hα₁'0 hsum1 hsr).1
    exact ⟨hw, hF S hSL hM hR hme heM he hm hRe hD hW.out V V (fun _ _ _ => rfl) 0 α₁' le_rfl hα₁'0 hsum1
      hsa r hr hsr⟩
  · -- the bonds
    intro bd Z
    refine (hb bd Z).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
    have hLq : (1 : ℝ) ≤ (S.L : ℝ) ^ (q.1 : ℕ) := one_le_pow₀ hL1
    have h18 : 18 * c / (S.L : ℝ) ^ (q.1 : ℕ) ≤ Real.log 2 := by
      have h1 : 18 * c / (S.L : ℝ) ^ (q.1 : ℕ) ≤ 18 * c := div_le_self (by positivity) hLq
      have h2 : 18 * c ≤ 1 / 2 := by nlinarith [mul_le_mul_of_nonneg_right hL6 hc0]
      linarith [Real.log_two_gt_d9]
    calc Real.exp (18 * c / (S.L : ℝ) ^ (q.1 : ℕ)) ≤ Real.exp (Real.log 2) := Real.exp_le_exp.2 h18
      _ = 2 := Real.exp_log (by norm_num)
  · -- the transports
    intro y x z path hd hp hz Z
    have hEnd : Blocks.dinf (Transports.pend x path) y.1 < S.L ^ S.toDomSeq.sc y.1 := by
      rw [hp.2.1]
      dsimp only [aB] at hz
      exact_mod_cast hz
    exact hPath' y x path (Or.inr hEnd) hp.1 (hp.2.2.trans_le hd) Z
  · -- the size of the blocks
    intro y
    exact (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right S.Lpos (S.toDomSeq.sc_le y.1))).trans_lt hFine
  · -- the size of the regions
    refine le_trans ?_ hRM21
    have hLM : (S.L : ℝ) ≤ (S.L : ℝ) ^ S.mM := by
      calc (S.L : ℝ) = (S.L : ℝ) ^ 1 := (pow_one _).symm
        _ ≤ _ := pow_le_pow_right₀ hL1 (by omega)
    nlinarith [mul_le_mul_of_nonneg_left hLM (by positivity : (0 : ℝ) ≤ 21 * S.L)]

end CoreLean.WalkFamilies
