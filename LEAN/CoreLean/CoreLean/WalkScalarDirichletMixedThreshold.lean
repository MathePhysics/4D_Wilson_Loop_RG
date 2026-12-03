import CoreLean.WalkScalarDirichletMixedChain

/-! Uniform mixed scalar walk estimates from the enlarged-cube hypotheses. -/

namespace CoreLean.WalkLocal

open Lattices WalkBridge PartitionUnity SmallFieldBlocks SmallFieldDecay
  SFBounds SFBox CompressedInverse

set_option maxHeartbeats 2400000 in
/-- The two end constants and the numerator of the commutator constants
are uniform in the sequence at fixed (L). -/
theorem scalar_walk_mixed_L2_coefficients (L N : ℕ) {C₁ C₂ : ℝ}
    (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂) :
    ∃ B K : ℝ, 0 ≤ B ∧ 0 ≤ K ∧ ∀ (S : SeqDom), S.L = L →
      scalarWalkFirstL2Coeff S N (dsf0 S) C₁ ≤ B ∧
      scalarWalkSingleL2Coeff S N (dsf0 S) C₁ ≤ B ∧
      scalarWalkInteriorL2Coeff S N (dsf0 S) C₁ C₂ ≤ K / (S.L : ℝ) ^ S.mM ∧
      scalarWalkLastL2Coeff S N (dsf0 S) C₁ C₂ ≤ K / (S.L : ℝ) ^ S.mM := by
  let d : ℝ := 1 / (128 * L)
  let e := Real.exp (2 * d)
  let f := Real.exp (d * (L + 2))
  let T : ℝ := 4 * N * (L : ℝ) ^ 4 + 72 * L
  let W₁ := (776 * max C₁ 3 * L + 3) * L
  let W := 96 * (L : ℝ) ^ 2 * (776 * max C₁ 3 * L + 3) +
    4 * (1000 * C₂ + 6000000 * max C₁ 3 ^ 2) * (L : ℝ) ^ 4 +
    4 * N * (776 * max C₁ 3 * L + 3) * L
  let K₀ := 4 * (1 + (L : ℝ) ^ 2 * W₁)
  let B₁ := (12 * L + W₁) * (T * e * e)
  let B₀ := T * e * f * ((12 * L + W₁) * K₀)
  let K₁ := W * (2 * L * T * e)
  let K₂ := T * e * f * (W * K₀)
  have hC₃ : 0 ≤ max C₁ 3 := le_max_of_le_left hC₁
  have hW₁ : 0 ≤ W₁ := by dsimp only [W₁]; positivity
  have hW : 0 ≤ W := by dsimp only [W]; positivity
  have hT : 0 ≤ T := by dsimp only [T]; positivity
  have hK₀ : 0 ≤ K₀ := by dsimp only [K₀]; positivity
  have he : 0 ≤ e := (Real.exp_pos _).le
  have hf : 0 ≤ f := (Real.exp_pos _).le
  have hB₁ : 0 ≤ B₁ := by dsimp only [B₁]; positivity
  have hK₁ : 0 ≤ K₁ := by dsimp only [K₁]; positivity
  refine ⟨max B₁ B₀, max K₁ K₂, le_max_of_le_left hB₁, le_max_of_le_left hK₁, ?_⟩
  intro S hSL
  subst L
  let M := (S.L : ℝ) ^ S.mM
  have hL : (1 : ℝ) ≤ S.L := by exact_mod_cast S.Lpos
  have hM : 1 ≤ M := one_le_pow₀ hL
  have hM₀ : 0 ≤ M := zero_le_one.trans hM
  have hk : W₁ / M ≤ W₁ := div_le_self hW₁ hM
  have hK : KFD2 S C₁ ≤ K₀ := by
    change 4 * (1 + (S.L : ℝ) ^ 2 * (W₁ / M)) ≤ 4 * (1 + (S.L : ℝ) ^ 2 * W₁)
    linarith only [mul_le_mul_of_nonneg_left hk (show 0 ≤ (S.L : ℝ) ^ 2 by positivity)]
  have h₁ : 12 * (S.L : ℝ) + W₁ / M ≤ 12 * S.L + W₁ := by linarith only [hk]
  refine ⟨?_, ?_, ?_, ?_⟩
  · apply le_trans _ (le_max_left B₁ B₀)
    exact mul_le_mul_of_nonneg_right h₁ (by positivity : 0 ≤ T * e * e)
  · apply le_trans _ (le_max_right B₁ B₀)
    change T * e * f * ((12 * (S.L : ℝ) + W₁ / M) * KFD2 S C₁) ≤ B₀
    have hprod := mul_le_mul h₁ hK
      (show 0 ≤ KFD2 S C₁ by unfold KFD2; positivity)
      (show 0 ≤ 12 * (S.L : ℝ) + W₁ by positivity)
    exact mul_le_mul_of_nonneg_left hprod (by positivity)
  · change W / M * (2 * S.L * T * e) ≤ max K₁ K₂ / M
    rw [div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_right (le_max_left K₁ K₂) hM₀
  · change T * e * f * (W / M * KFD2 S C₁) ≤ max K₁ K₂ / M
    calc
      _ ≤ T * e * f * (W / M * K₀) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hK (div_nonneg hW hM₀)) (by positivity)
      _ = K₂ / M := by dsimp only [K₂]; ring
      _ ≤ _ := div_le_div_of_nonneg_right (le_max_right K₁ K₂) hM₀

variable {N : ℕ} [NeZero N]
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

set_option maxHeartbeats 5300000 in
-- Both walk lengths use the local frames at dependent lattice indices.
/-- Both signs of each derivative in the mixed scalar walk bound,
with common constants chosen before the sequence and the configuration. -/
theorem scalar_dirichlet_walk_mixed_L2_of_small_on (G : GaugeGroup N) (hGc : IsClosed G.mats)
    (hG : G.LieInput) (hconn : IsConnected (G.carrier : Set Matˣ)) (L : ℕ) (hL : 3 ≤ L) :
    ∃ m₀ : ℕ, ∃ a B Cw : ℝ, 2 ≤ m₀ ∧ 0 < a ∧ 0 ≤ B ∧ 0 ≤ Cw ∧
      ∀ (S : SeqDom), S.L = L → ∀ (hM : 12 ≤ S.L ^ S.mM) (hR : 12 * S.L ≤ S.R)
        {e m' : ℕ} (hme : m' + 1 ≤ e) (heM : e + 1 ≤ S.mM),
        3 ≤ S.mM → 2 ≤ e → m₀ ≤ m' → 21 * L ≤ S.L ^ (e - m') →
        (S.toContSeq).r1 (7 / 16) (dsf0 S) ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ) →
        ∀ {ΩD : Set (Tor (ellT S.L S.mT))} (hD : GridDirichlet S hM hR ΩD),
          WideDom S (S.ef ⁻¹' ΩD) →
          ∀ (U V : Config N (SequenceAverages.N0 S)),
            (∀ μ x, x ∈ nearD S (S.ef ⁻¹' ΩD) → U μ x = V μ x) →
          ∀ (α₀ α₁ : ℝ), 0 ≤ α₀ → 0 ≤ α₁ → α₀ + α₁ ≤ a →
            (∀ q (_hq : (toDomainsDirichlet S hM hR hD).InD q),
              SmallOn G S q.1 (tcube S q.1 (cubeC (S := S) hM hR (q := q)) 5) V α₀ α₁) →
          ∀ (s : Bool) (κ : Fin 4) (t : Bool) (ν : Fin 4)
            (q : (WalkBridge.toScales S hM hR).Idx) (l : List (WalkBridge.toScales S hM hR).Idx)
            (y y' : Bp S) (f : Site (SequenceAverages.N0 S) → Mat),
            (∀ x, x ∉ Blk S.toDomSeq (S.toDomSeq.sc y'.1) y'.1 → f x = 0) →
            ∀ Dω : ℝ, WalksG.IsLow (ptsB hM hR) (fun (x z : Bp S) => S.dF x.1 z.1) l y y' Dω →
            let H := hCDir (N := N) S hM hR hD
            let K := fun q => cinv (piD (scalarCubeDir (S := S) hM hR hme heM hD q))
              (scalarCubeOp hM hR hme heM hD U q)
            let Δ := DeltaS S.toDomSeq U (Wf S U)
            nrm2 S (Dd s U κ (WalksG.walkTerm Δ H K q l (Dd t U ν f))) y ≤
              B * (Cw / (S.L : ℝ) ^ S.mM) ^ l.length * Real.exp (-(dsf0 S / 2 * Dω)) *
                Real.sqrt (∑ x, hs2 (f x)) := by
  classical
  obtain ⟨m₀, hm₀, a₀, ha₀, hframe₀⟩ := clipped_scalar_frame_and_bonds G hGc hG hconn L hL
  obtain ⟨C₁, hC₁, hLip⟩ := prof_lip
  obtain ⟨C₂, hC₂, hSecond⟩ := prof_second
  obtain ⟨B, K, hB, hK, hcoeff⟩ := scalar_walk_mixed_L2_coefficients L N hC₁ hC₂
  let a := min (1 / 32 : ℝ) (a₀ / (18 * (L : ℝ) ^ 2))
  let d : ℝ := 1 / (128 * L)
  let c := 2 ^ 21 * (L : ℝ) ^ 8 * Real.exp (2 * (7 / 16 * d)) * (7 / 16 * d)⁻¹ ^ 4
  have hL₀ : 0 < (L : ℝ) := by exact_mod_cast (show 0 < L by omega)
  have hc : 0 ≤ c := by dsimp only [c]; positivity
  refine ⟨m₀, a, B, K * c, hm₀, lt_min (by norm_num) (div_pos ha₀ (by positivity)),
    hB, mul_nonneg hK hc, ?_⟩
  intro S hSL hM hR e m' hme heM hM₃ he hm hRe hsum ΩD hD hwide U V hUV α₀ α₁ hα₀ hα₁ hα hsmall
    s κ t ν q l y y' f hf Dω hDω
  subst L
  have hα₀₁ : α₀ + α₁ ≤ 1 / 32 := hα.trans (min_le_left _ _)
  have hαa : 18 * (S.L : ℝ) ^ 2 * (α₀ + α₁) ≤ a₀ := by
    rw [mul_comm]
    exact (le_div_iff₀ (show 0 < 18 * (S.L : ℝ) ^ 2 by positivity)).mp (hα.trans (min_le_right _ _))
  have hframe := fun q hq =>
    (hframe₀ S rfl hM hR hme heM he hm hRe hD hwide U V hUV α₀ α₁ hα₀ hα₁ hα₀₁ hαa q hq
      (hsmall q hq)).2
  obtain ⟨hfirst, hsingle, hinterior, hlast⟩ := hcoeff S rfl
  have hδ := dsf0_pos S
  have hSsum (x : Bp S) :
      (∑ z : Bp S, Real.exp (-(dsf0 S / 2 * S.dF x.1 z.1))) ≤ c := by
    refine (Finset.sum_le_sum fun z _ => Real.exp_le_exp.2 ?_).trans (hsum_inst S hsum x)
    have hz := mul_nonneg hδ.le (S.dF_nonneg x.1 z.1)
    nlinarith only [hz]
  induction l using List.reverseRecOn with
  | nil =>
      have hb := scalar_dirichlet_walk_empty_mixed_L2 hM hR hme heM hD U hM₃
        hC₁ hLip hframe s κ t ν q y y' f hf
      refine hb.trans ?_
      have hlow : Dω ≤ S.dF y.1 y'.1 := hDω
      have hexp : Real.exp (-(dsf0 S * S.dF y.1 y'.1)) ≤ Real.exp (-(dsf0 S / 2 * Dω)) := by
        apply Real.exp_le_exp.2
        have h₁ := mul_le_mul_of_nonneg_left hlow hδ.le
        have h₂ := mul_nonneg hδ.le (S.dF_nonneg y.1 y'.1)
        nlinarith only [h₁, h₂]
      simp only [List.length_nil, pow_zero, mul_one]
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul hsingle hexp (Real.exp_pos _).le hB) (Real.sqrt_nonneg _)
  | append_singleton l qn _ =>
      let b := K / (S.L : ℝ) ^ S.mM
      have hb : 0 ≤ b := div_nonneg hK (by positivity)
      have ht := scalar_dirichlet_walk_mixed_L2 hM hR hme heM hD U hM₃ hδ
        hC₁ hLip hC₂ hSecond hframe hb hinterior hlast hSsum s κ t ν q qn l y y' f hf Dω hDω
      refine ht.trans ?_
      simp only [List.length_append, List.length_singleton]
      rw [show K * c / (S.L : ℝ) ^ S.mM = b * c by dsimp only [b]; ring]
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right hfirst (by positivity)) (Real.exp_pos _).le)
        (Real.sqrt_nonneg _)

end CoreLean.WalkLocal
