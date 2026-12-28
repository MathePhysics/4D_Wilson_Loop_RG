module

public import CoreLean.ParametrixII

@[expose] public section

/-! # `lem:parametrix-walks`(iii): the inverse of `x + 𝒜` on the data on `S`

BALABAN_CORE.tex, l. 9862, 9876–9882. Operator facts: `h̄1_T = 1_Th̄ = h̄` when `h̄` vanishes off `T` (`hMul_restr`,
`restr_hMul`), `1_T1_{T'} = 1_T` for `T ⊆ T'` (`restr_restr`), `Σ_□h̄_□² = 1_S` (`sum_hMul_sq`), and the terms of a
family of data are summable in the operator norm (`family_clm_summable`: `‖𝒜_ι‖ ≤ Mb_ι`). -/

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace WalkFamilies

open Lattices SeqDom SequenceAverages SequenceIndex WalkLocal WalkBridge PartitionUnity

variable {N : ℕ} [NeZero N] {S : SeqDom} {hM : 12 ≤ S.L ^ S.mM} {hR : 12 * S.L ≤ S.R}
variable {ΩD : Set (Tor (ellT S.L S.mT))} {hD : GridDirichlet S hM hR ΩD} {RW : ℕ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "Dat" => (LBond S → Mat) →L[ℂ] (LBond S → Mat)

open Classical in
lemma restr_apply (T : Set (LBond S)) (f : LBond S → Mat) (c : LBond S) :
    restrBonds (N := N) T f c = if c ∈ T then f c else 0 := by
  simp only [restrBonds, LinearMap.coe_toContinuousLinearMap', LinearMap.pi_apply]
  split_ifs <;> simp

lemma hMul_restr (h : LBond S → ℝ) (T : Set (LBond S)) (hT : ∀ c ∉ T, h c = 0) :
    (hMul (N := N) h).comp (restrBonds (N := N) T) = hMul (N := N) h := by
  ext f c
  simp only [ContinuousLinearMap.comp_apply, hMul_apply, restr_apply]
  split_ifs with hc
  · rfl
  · rw [hT c hc]; simp

lemma restr_hMul (h : LBond S → ℝ) (T : Set (LBond S)) (hT : ∀ c ∉ T, h c = 0) :
    (restrBonds (N := N) T).comp (hMul (N := N) h) = hMul (N := N) h := by
  ext f c
  simp only [ContinuousLinearMap.comp_apply, hMul_apply, restr_apply]
  split_ifs with hc
  · rfl
  · rw [hT c hc]; simp

lemma restr_restr {T T' : Set (LBond S)} (h : T ⊆ T') :
    (restrBonds (N := N) T).comp (restrBonds (N := N) T') = restrBonds (N := N) T ∧
      (restrBonds (N := N) T').comp (restrBonds (N := N) T) = restrBonds (N := N) T := by
  constructor <;>
  · ext f c
    simp only [ContinuousLinearMap.comp_apply, restr_apply]
    by_cases h1 : c ∈ T
    · simp [h1, h h1]
    · simp [h1]

/-- **`1_SΣ_□h̄_□² = 1_S`** where the squares of the `h̄_□` sum to one on `S`. -/
lemma restr_sum_hMul_sq {D : Type*} [Fintype D] (hbar : D → LBond S → ℝ) (Sb : Set (LBond S))
    (hsum : ∀ c ∈ Sb, ∑ d, hbar d c ^ 2 = 1) :
    ∑ d, (restrBonds (N := N) Sb).comp ((hMul (N := N) (hbar d)).comp (hMul (N := N) (hbar d))) =
      restrBonds (N := N) Sb := by
  ext f c
  simp only [ContinuousLinearMap.sum_apply, ContinuousLinearMap.comp_apply, hMul_apply, restr_apply, smul_smul,
    Finset.sum_apply]
  split_ifs with hc
  · rw [← Finset.sum_smul, show ∑ d, ((hbar d c : ℝ) : ℂ) * ((hbar d c : ℝ) : ℂ) =
      ((∑ d, hbar d c ^ 2 : ℝ) : ℂ) by push_cast; ring_nf, hsum c hc]
    simp
  · simp

/-- The multiplication by a function commutes with the restriction to a set of bonds; if the function vanishes on
`S ∖ T`, `T ⊂ S`, then `1_Sh̄ = h̄1_T`. -/
lemma restr_hMul_eq (h : LBond S → ℝ) {T Sb : Set (LBond S)} (hTS : T ⊆ Sb) (hT : ∀ c ∈ Sb, c ∉ T → h c = 0) :
    (restrBonds (N := N) Sb).comp (hMul (N := N) h) = (hMul (N := N) h).comp (restrBonds (N := N) T) ∧
      (hMul (N := N) h).comp (restrBonds (N := N) Sb) = (hMul (N := N) h).comp (restrBonds (N := N) T) ∧
      (restrBonds (N := N) T).comp (hMul (N := N) h) = (hMul (N := N) h).comp (restrBonds (N := N) T) := by
  refine ⟨?_, ?_, ?_⟩ <;>
  · ext f c
    simp only [ContinuousLinearMap.comp_apply, hMul_apply, restr_apply]
    by_cases h1 : c ∈ T
    · simp [h1, hTS h1]
    · by_cases h2 : c ∈ Sb
      · simp [h1, h2, hT c h2 h1]
      · simp [h1, h2]

/-- **One cube of the identity `eq:parametrix`** (core l. 9878), in a ring: with `Xh = hX`, `𝒜 = P + E'`, the
restrictions `R` to `S_□` and `R_S` to `S`, `R_Sh = hR = Rh`, `RΓ = Γ`, `R(X + P)RΓ = R`:
`R_S(X + 𝒜)hΓh = R_Sh² + R_S(hRE'R + (𝒜h - h𝒜))Γh`. -/
lemma parametrix_step {Rg : Type*} [Ring Rg] (X A P E' h R RS Γ : Rg) (hX : X * h = h * X) (hA : A = P + E')
    (hRS : RS * h = h * R) (hRR : R * R = R) (hRΓ : R * Γ = Γ) (hFΓ : R * ((X + P) * R) * Γ = R) :
    RS * ((X + A) * (h * (Γ * h))) =
      RS * (h * h) + RS * ((h * (R * (E' * R)) + (A * h - h * A)) * (Γ * h)) := by
  have e1 : (X + A) * (h * (Γ * h)) = h * ((X + A) * (Γ * h)) + (A * h - h * A) * (Γ * h) := by
    have : (X + A) * (h * (Γ * h)) = (X * h) * (Γ * h) + A * (h * (Γ * h)) := by noncomm_ring
    rw [this, hX]
    noncomm_ring
  have e2 : RS * (h * ((X + A) * (Γ * h))) = RS * (h * h) + RS * (h * (R * (E' * R)) * (Γ * h)) := by
    calc RS * (h * ((X + A) * (Γ * h))) = (RS * h) * ((X + A) * (R * Γ)) * h := by rw [hRΓ]; noncomm_ring
      _ = h * (R * ((X + P) * R) * Γ) * h + (h * (R * R)) * (E' * R) * (Γ * h) := by rw [hRS, hA, hRR]; noncomm_ring
      _ = (h * R) * h + (h * R) * (R * (E' * R)) * (Γ * h) := by rw [hFΓ]; noncomm_ring
      _ = _ := by rw [← hRS]; noncomm_ring
  rw [e1, mul_add, e2, add_mul, mul_add, add_assoc]

variable {G : GaugeGroup N} {𝔔 : DomFamily (S := S) (hM := hM) (hR := hR) (N := N)}

open Classical in
/-- **The terms of a family of data are summable in the operator norm** at a quadruple admissible on `T^{(0)}`:
`‖𝒦_ι‖ ≤ max(C, 0)(Σ_y a_y^p)#𝐁 · b_ι` (`term_norm_le`, `[f]_y ≤ ‖f‖`), and `Σ_ιb_ι` converges. -/
lemma family_clm_summable (hRM : S.L ≤ S.R * S.L ^ S.mM) {B : ℝ} {p : ℤ} {δ : ℝ} (hδ : 0 ≤ δ) {I : Type*}
    {ω : I → RWalk hD RW} {b : I → ℝ} {K : I → Quad S N → Dat}
    (hK : IsWalkFamily G (dataKind S) (dataKind S) 𝔔 B p δ ω b K) (Φ : Quad S N)
    (hΦ : Admissible hD RW 𝔔 Set.univ Φ) : Summable fun ι => K ι Φ := by
  have hκ := dataKind_isBlockNorm (N := N) S hRM
  obtain ⟨C, hC⟩ := hκ.dominates Φ.U
  obtain ⟨M, hM0, hMdef⟩ : ∃ M : ℝ, 0 ≤ M ∧ M = max C 0 * (∑ y : Bp S, vectorBlockSpacing S y.1 ^ p) *
      (Fintype.card (Bp S) : ℝ) :=
    ⟨_, mul_nonneg (mul_nonneg (le_max_right _ _) (Finset.sum_nonneg fun y _ =>
      zpow_nonneg (vectorBlockSpacing_pos S y.1).le _)) (Nat.cast_nonneg _), rfl⟩
  have hb : Summable b := summable_of_sum_le hK.b_nonneg fun u => sum_b_le hK u
  refine Summable.of_norm_bounded (hb.mul_left M) fun ι => ?_
  refine ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg hM0 (hK.b_nonneg ι)) fun f => ?_
  have h1 := term_norm_le hK hκ hκ hδ Φ ι (hΦ.mono (Set.subset_univ _)) f hC
  have h2 : ∀ y' : Bp S, (dataKind (N := N) S).blk Φ.U f y' ≤ ‖f‖ := fun y' =>
    dataKind_blk_le S Φ.U f y' (fun c _ => norm_le_pi_norm f c) (norm_nonneg _)
  have h3 : ∑ y' : Bp S, (dataKind (N := N) S).blk Φ.U f y' ≤ (Fintype.card (Bp S) : ℝ) * ‖f‖ := by
    calc _ ≤ ∑ _y' : Bp S, ‖f‖ := Finset.sum_le_sum fun y' _ => h2 y'
      _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  refine h1.trans ?_
  rw [hMdef]
  have h4 : ∑ y : Bp S, vectorBlockSpacing S y.1 ^ p * ∑ y' : Bp S, (dataKind (N := N) S).blk Φ.U f y' ≤
      (∑ y : Bp S, vectorBlockSpacing S y.1 ^ p) * ((Fintype.card (Bp S) : ℝ) * ‖f‖) := by
    rw [Finset.sum_mul]
    exact Finset.sum_le_sum fun y _ => mul_le_mul_of_nonneg_left h3
      (zpow_nonneg (vectorBlockSpacing_pos S y.1).le _)
  calc max C 0 * (∑ y : Bp S, vectorBlockSpacing S y.1 ^ p * ∑ y' : Bp S, (dataKind (N := N) S).blk Φ.U f y') * b ι
      ≤ max C 0 * ((∑ y : Bp S, vectorBlockSpacing S y.1 ^ p) * ((Fintype.card (Bp S) : ℝ) * ‖f‖)) * b ι :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h4 (le_max_right _ _)) (hK.b_nonneg ι)
    _ = _ := by ring

open Classical in
/-- The data vanishing at the bonds whose first end lies in `X` have the restriction `0` to `X`. -/
lemma rest_eq_zero (X : Set (Site (SequenceAverages.N0 S))) (g : LBond S → Mat)
    (hg : ∀ c, BlockFormDirichlet.LayerBump.initialFine S c ∈ X → g c = 0) :
    (dataKind (N := N) S).rest X g = 0 := by
  funext c
  simp only [dataKind, Pi.zero_apply]
  split_ifs with h
  · exact hg c h
  · rfl

open Classical in
/-- **The error terms sum to `Θ = -Σ_□(h̄_□E_□ + [𝒜, h̄_□])Γ_□h̄_□`**, `E_□ = 1_{S_□}(Σ_{ι ∉ I_□}𝒜_ι)1_{S_□}`, at a
quadruple admissible on `T^{(0)}` where `Σ_ι𝒜_ι = 𝒜` in the operator norm: the pairs which do not meet vanish (the
output of `Γ_□h̄_□` vanishes off `□̃^{r_*+4}`, `𝒜_ι` reads on the last cube of `ω(ι)`), and the sum over `ι` at a fixed
`(□, kind)` is that of `𝒜` (or of its terms off `I_□`). -/
lemma theta_hasSum (hRM : S.L ≤ S.R * S.L ^ S.mM) {q : ℤ} {δ A θ CΓ : ℝ} {I : Type} (ω : I → RWalk hD RW)
    (b : I → ℝ) (Aι : I → Quad S N → Dat) (hA : IsWalkFamily G (dataKind S) (dataKind S) 𝔔 A q δ ω b Aι)
    (rs : ℕ) (Ssq : Cube S hM hR → Set (LBond S)) (Isq : Cube S hM hR → Set I) (hbar : Cube S hM hR → LBond S → ℝ)
    (Γ : Cube S hM hR → Quad S N → Dat)
    (ω₁ : {sq : Cube S hM hR // (toDomainsDirichlet S hM hR hD).InD sq} → RWalk hD RW)
    (hfirst₁ : ∀ sq, (ω₁ sq).first = (sq.1, rs))
    {b₂ : {sq : Cube S hM hR // (toDomainsDirichlet S hM hR hD).InD sq} → ℝ}
    (hF2 : IsWalkFamily G (dataKind S) (dataKind S) 𝔔 CΓ (-q) θ ω₁ b₂
      (fun sq Φ => (Γ sq.1 Φ).comp (hMul (hbar sq.1))))
    (Φ : Quad S N) (hΦ : Admissible hD RW 𝔔 Set.univ Φ) (Aop : Dat) (hAs : HasSum (fun ι => Aι ι Φ) Aop)
    (hΘs : ∀ f, Summable fun k : ErrIdx ω Isq rs =>
      (errOp (Aι k.1.1 Φ) (hbar k.1.2.1.1) (Ssq k.1.2.1.1) k.1.2.2).comp
        ((Γ k.1.2.1.1 Φ).comp (hMul (hbar k.1.2.1.1))) f) (f : LBond S → Mat) :
    HasSum (fun k : ErrIdx ω Isq rs => (errOp (Aι k.1.1 Φ) (hbar k.1.2.1.1) (Ssq k.1.2.1.1) k.1.2.2).comp
        ((Γ k.1.2.1.1 Φ).comp (hMul (hbar k.1.2.1.1))) f)
      (-(∑ d : {sq : Cube S hM hR // (toDomainsDirichlet S hM hR hD).InD sq},
        (((hMul (hbar d.1)).comp ((restrBonds (Ssq d.1)).comp ((∑' ι : ↥(Isq d.1)ᶜ, Aι ι.1 Φ).comp
          (restrBonds (Ssq d.1)))) + ((Aop.comp (hMul (hbar d.1))) - (hMul (hbar d.1)).comp Aop)).comp
            ((Γ d.1 Φ).comp (hMul (hbar d.1)))) f)) := by
  -- the summand on all triples `(ι, □, kind)`
  obtain ⟨Y, hY⟩ : ∃ Y : {sq : Cube S hM hR // (toDomainsDirichlet S hM hR hD).InD sq} → LBond S → Mat,
      ∀ d, Y d = (Γ d.1 Φ).comp (hMul (hbar d.1)) f := ⟨_, fun _ => rfl⟩
  obtain ⟨T, hT⟩ : ∃ T : I × {sq : Cube S hM hR // (toDomainsDirichlet S hM hR hD).InD sq} × Bool → LBond S → Mat,
      ∀ p, T p = if p.2.2 then (if p.1 ∈ Isq p.2.1.1 then 0 else
        -((hMul (hbar p.2.1.1)) ((restrBonds (Ssq p.2.1.1)) (Aι p.1 Φ ((restrBonds (Ssq p.2.1.1)) (Y p.2.1))))))
        else -(Aι p.1 Φ ((hMul (hbar p.2.1.1)) (Y p.2.1)) - (hMul (hbar p.2.1.1)) (Aι p.1 Φ (Y p.2.1))) :=
    ⟨_, fun _ => rfl⟩
  -- on the indices of (i) it is the error term
  have hval : ∀ k : ErrIdx ω Isq rs, T k.1 = (errOp (Aι k.1.1 Φ) (hbar k.1.2.1.1) (Ssq k.1.2.1.1) k.1.2.2).comp
      ((Γ k.1.2.1.1 Φ).comp (hMul (hbar k.1.2.1.1))) f := by
    intro k
    obtain ⟨⟨ι, d, kind⟩, hmeet, hI⟩ := k
    rw [hT]
    cases kind
    · rw [if_neg Bool.false_ne_true]
      simp [errOp, hY]
    · rw [if_pos rfl, if_neg (hI rfl)]
      simp [errOp, hY]
  -- off them it vanishes
  have hout : ∀ p ∉ Set.range (Subtype.val : ErrIdx ω Isq rs → _), T p = 0 := by
    rintro ⟨ι, d, kind⟩ hp
    by_cases hmeet : (enl d.1 (rs + 4) ∩ enl (ω ι).last.1 ((ω ι).last.2 + 4)).Nonempty
    · -- the kind `true` with `ι ∈ I_□`
      have hk : kind = true ∧ ι ∈ Isq d.1 := by
        by_contra hc
        refine hp ⟨⟨(ι, d, kind), hmeet, fun hk => fun hι => hc ⟨hk, hι⟩⟩, rfl⟩
      rw [hT]
      simp only [hk.1, if_true, if_pos hk.2]
    · -- the output of `Γ_□h̄_□` vanishes on the last cube of `ω(ι)`
      have hz : ∀ c, BlockFormDirichlet.LayerBump.initialFine S c ∈ enl (ω ι).last.1 ((ω ι).last.2 + 4) →
          Y d c = 0 := by
        intro c hc
        have hv := hF2.vanishes_first d Φ (hΦ.mono (Set.subset_univ _)) f (layerInitialCenter c) (by
          rw [hfirst₁, layerInitialCenter_val S hRM c]
          exact fun h' => hmeet ⟨_, h', hc⟩)
        have hle := le_dataKind_blk S Φ.U (Y d) (c := c) rfl
        rw [hY] at hle ⊢
        rw [hv] at hle
        exact norm_le_zero_iff.mp hle
      have hread := fun g => hA.reads_last ι Φ (hΦ.mono (Set.subset_univ _)) g
      have h0 : ∀ g : LBond S → Mat, (∀ c, BlockFormDirichlet.LayerBump.initialFine S c ∈
          enl (ω ι).last.1 ((ω ι).last.2 + 4) → g c = 0) → Aι ι Φ g = 0 := fun g hg => by
        rw [hread g, rest_eq_zero _ g hg, map_zero]
      rw [hT]
      have e1 : Aι ι Φ ((hMul (hbar d.1)) (Y d)) = 0 := h0 _ fun c hc => by rw [hMul_apply, hz c hc, smul_zero]
      have e2 : Aι ι Φ (Y d) = 0 := h0 _ hz
      have e3 : Aι ι Φ ((restrBonds (Ssq d.1)) (Y d)) = 0 := h0 _ fun c hc => by
        rw [restr_apply, hz c hc]
        simp
      cases kind
      · simp [e1, e2]
      · simp [e3]
  -- the sums over `ι` at a fixed `(□, kind)`
  have hfib : ∀ a : {sq : Cube S hM hR // (toDomainsDirichlet S hM hR hD).InD sq} × Bool,
      HasSum (fun ι => T (ι, a)) (if a.2 then
        -((hMul (hbar a.1.1)) ((restrBonds (Ssq a.1.1)) ((∑' ι : ↥(Isq a.1.1)ᶜ, Aι ι.1 Φ)
          ((restrBonds (Ssq a.1.1)) (Y a.1)))))
        else -(Aop ((hMul (hbar a.1.1)) (Y a.1)) - (hMul (hbar a.1.1)) (Aop (Y a.1)))) := by
    rintro ⟨d, kind⟩
    cases kind
    · simp only [hT, Bool.false_eq_true, if_false]
      exact (((ContinuousLinearMap.apply ℂ _ ((hMul (hbar d.1)) (Y d))).hasSum hAs).sub
        ((hMul (hbar d.1)).hasSum ((ContinuousLinearMap.apply ℂ _ (Y d)).hasSum hAs))).neg
    · simp only [hT, if_true]
      have hsub : HasSum (fun ι : ↥(Isq d.1)ᶜ => Aι ι.1 Φ) (∑' ι : ↥(Isq d.1)ᶜ, Aι ι.1 Φ) :=
        (hAs.summable.subtype _).hasSum
      have hind := (hasSum_subtype_iff_indicator (f := fun ι => Aι ι Φ) (s := (Isq d.1)ᶜ)).mp hsub
      obtain ⟨Lm, hLm⟩ : ∃ Lm : Dat →L[ℂ] (LBond S → Mat), ∀ B, Lm B =
          -((hMul (hbar d.1)) ((restrBonds (Ssq d.1)) (B ((restrBonds (Ssq d.1)) (Y d))))) :=
        ⟨-((hMul (hbar d.1)).comp ((restrBonds (Ssq d.1)).comp
          (ContinuousLinearMap.apply ℂ _ ((restrBonds (Ssq d.1)) (Y d))))), fun B => rfl⟩
      have h2 := Lm.hasSum hind
      rw [hLm] at h2
      refine h2.congr_fun fun ι => ?_
      rw [hLm]
      by_cases hι : ι ∈ Isq d.1
      · rw [if_pos hι, Set.indicator_of_notMem (by simpa using hι), ContinuousLinearMap.zero_apply, map_zero,
          map_zero, neg_zero]
      · rw [if_neg hι, Set.indicator_of_mem (by simpa using hι)]
  -- the total
  have hsumT : Summable T := by
    have hs := hΘs f
    have e : (fun k : ErrIdx ω Isq rs => (errOp (Aι k.1.1 Φ) (hbar k.1.2.1.1) (Ssq k.1.2.1.1) k.1.2.2).comp
        ((Γ k.1.2.1.1 Φ).comp (hMul (hbar k.1.2.1.1))) f) = T ∘ Subtype.val := funext fun k => (hval k).symm
    rw [e] at hs
    exact (Subtype.val_injective.summable_iff hout).mp hs
  have htot : HasSum T (∑ a : {sq : Cube S hM hR // (toDomainsDirichlet S hM hR hD).InD sq} × Bool,
      (if a.2 then -((hMul (hbar a.1.1)) ((restrBonds (Ssq a.1.1)) ((∑' ι : ↥(Isq a.1.1)ᶜ, Aι ι.1 Φ)
          ((restrBonds (Ssq a.1.1)) (Y a.1)))))
        else -(Aop ((hMul (hbar a.1.1)) (Y a.1)) - (hMul (hbar a.1.1)) (Aop (Y a.1))))) := by
    have e := hsumT.tsum_prod' fun ι => (Summable.of_finite (f := fun a => T (ι, a)))
    rw [show (fun ι => ∑' a, T (ι, a)) = fun ι => ∑ a, T (ι, a) from funext fun ι => tsum_fintype _] at e
    rw [Summable.tsum_finsetSum (f := fun a ι => T (ι, a)) (s := Finset.univ) (fun a _ => (hfib a).summable)] at e
    rw [show (∑ a, ∑' ι, T (ι, a)) = _ from Finset.sum_congr rfl fun a _ => (hfib a).tsum_eq] at e
    rw [← e]
    exact hsumT.hasSum
  have htot' := (Subtype.val_injective.hasSum_iff hout).mpr htot
  have e : T ∘ Subtype.val = fun k : ErrIdx ω Isq rs => (errOp (Aι k.1.1 Φ) (hbar k.1.2.1.1) (Ssq k.1.2.1.1)
      k.1.2.2).comp ((Γ k.1.2.1.1 Φ).comp (hMul (hbar k.1.2.1.1))) f := funext hval
  rw [e] at htot'
  convert htot' using 1
  rw [Fintype.sum_prod_type]
  simp only [Fintype.sum_bool, if_true, Bool.false_eq_true, if_false, ← hY]
  simp only [ContinuousLinearMap.sum_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.add_apply,
    ContinuousLinearMap.sub_apply, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun d _ => ?_
  simp only [hY, ContinuousLinearMap.comp_apply]
  abel

/-- In finite dimension a right inverse of `X` on the range of an idempotent `P` with `X = PXP`, `Y = PYP` is a left
inverse there (`mul_eq_one_comm` for `X + (1 - P)`). -/
lemma left_of_right {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
    (X Y P : V →L[ℂ] V) (hP : P * P = P) (hXl : P * X = X) (hXr : X * P = X) (hYl : P * Y = Y) (hYr : Y * P = Y)
    (h : X * Y = P) : Y * X = P := by
  have h1 : (X + (1 - P)) * (Y + (1 - P)) = 1 := by
    have e : (X + (1 - P)) * (Y + (1 - P)) = X * Y + (X - X * P) + (Y - P * Y) + (1 - P - P + P * P) := by
      noncomm_ring
    rw [e, h, hXr, hYl, hP]
    abel
  have hl : ((X + (1 - P) : V →L[ℂ] V) : V →ₗ[ℂ] V) * ((Y + (1 - P) : V →L[ℂ] V) : V →ₗ[ℂ] V) = 1 := by
    ext f
    exact congrArg (fun A : V →L[ℂ] V => A f) h1
  have hr := mul_eq_one_comm.mp hl
  have h2 : (Y + (1 - P)) * (X + (1 - P)) = 1 := by
    ext f
    exact LinearMap.congr_fun hr f
  have e : (Y + (1 - P)) * (X + (1 - P)) = Y * X + (Y - Y * P) + (X - P * X) + (1 - P - P + P * P) := by
    noncomm_ring
  rw [e, hYr, hXl, hP] at h2
  have h3 : Y * X + (Y - Y) + (X - X) + (1 - P - P + P) = Y * X + (1 - P) := by abel
  rw [h3] at h2
  calc Y * X = Y * X + (1 - P) - (1 - P) := by abel
    _ = P := by rw [h2]; abel

open Classical in
/-- **`lem:parametrix-walks`(iii)** at a quadruple admissible on `T^{(0)}` where `(𝒜_ι)` is an expansion of `𝒜`. -/
theorem parametrix_iii_core (hsep : 27 * ((20 + 2 * RW) * S.L) ≤ S.R) (q : ℤ) (δ A θ CΓ θΘ : ℝ) (hδ0 : 0 ≤ δ)
    (hθ : 0 < θ) {I : Type} (ω : I → RWalk hD RW) (b : I → ℝ) (Aι : I → Quad S N → Dat)
    (hA : IsWalkFamily G (dataKind S) (dataKind S) 𝔔 A q δ ω b Aι)
    (rs : ℕ) (Sb : Set (LBond S)) (Ssq : Cube S hM hR → Set (LBond S)) (Isq : Cube S hM hR → Set I)
    (hbar : Cube S hM hR → LBond S → ℝ) (hSsq : ∀ sq, Ssq sq ⊆ Sb) (hhv : ∀ sq, ∀ c ∈ Sb, c ∉ Ssq sq → hbar sq c = 0)
    (hsum : ∀ c ∈ Sb, ∑ d : {sq : Cube S hM hR // (toDomainsDirichlet S hM hR hD).InD sq}, hbar d.1 c ^ 2 = 1)
    (x : ℂ) (Γ : Cube S hM hR → Quad S N → Dat)
    (ω₁ : {sq : Cube S hM hR // (toDomainsDirichlet S hM hR hD).InD sq} → RWalk hD RW)
    (hfirst₁ : ∀ sq, (ω₁ sq).first = (sq.1, rs))
    {b₁ b₂ : {sq : Cube S hM hR // (toDomainsDirichlet S hM hR hD).InD sq} → ℝ}
    (hF1 : IsWalkFamily G (dataKind S) (dataKind S) 𝔔 CΓ (-q) θ ω₁ b₁
      (fun sq Φ => (hMul (hbar sq.1)).comp ((Γ sq.1 Φ).comp (hMul (hbar sq.1)))))
    (hF2 : IsWalkFamily G (dataKind S) (dataKind S) 𝔔 CΓ (-q) θ ω₁ b₂
      (fun sq Φ => (Γ sq.1 Φ).comp (hMul (hbar sq.1))))
    (ωΘ : ErrIdx ω Isq rs → RWalk hD RW) {bΘ : ErrIdx ω Isq rs → ℝ}
    (hΘ : IsWalkFamily G (dataKind S) (dataKind S) 𝔔 θΘ 0 (θ / 2) ωΘ bΘ
      (fun k Φ => (errOp (Aι k.1.1 Φ) (hbar k.1.2.1.1) (Ssq k.1.2.1.1) k.1.2.2).comp
        ((Γ k.1.2.1.1 Φ).comp (hMul (hbar k.1.2.1.1)))))
    (hr1 : (S.toContSeq).r1 (1 / 4) (θ / 4) ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ))
    (hr2 : (S.toContSeq).r1 (1 / 2) (θ / 4) ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ))
    (hsmall : (S.toContSeq).c1 (1 / 2) (θ / 4) * countN2 S.L RW * θΘ ≤ 1 / 2)
    (Φ : Quad S N) (Aop : Dat) (hΦ : Admissible hD RW 𝔔 Set.univ Φ) (hexp : IsWalkExpansion Aι Φ Aop)
    (hΓ : ∀ sq : {sq : Cube S hM hR // (toDomainsDirichlet S hM hR hD).InD sq},
      ((restrBonds (Ssq sq.1)).comp ((x • ContinuousLinearMap.id ℂ _ + ∑' ι : Isq sq.1, Aι ι.1 Φ).comp
        (restrBonds (Ssq sq.1)))).comp (Γ sq.1 Φ) = restrBonds (Ssq sq.1) ∧
      (Γ sq.1 Φ).comp ((restrBonds (Ssq sq.1)).comp ((x • ContinuousLinearMap.id ℂ _ +
        ∑' ι : Isq sq.1, Aι ι.1 Φ).comp (restrBonds (Ssq sq.1)))) = restrBonds (Ssq sq.1) ∧
      Γ sq.1 Φ = (Γ sq.1 Φ).comp (restrBonds (Ssq sq.1))) :
    ∃ Inv : Dat,
      ((restrBonds Sb).comp ((x • ContinuousLinearMap.id ℂ _ + Aop).comp (restrBonds Sb))).comp Inv =
        restrBonds Sb ∧
      Inv.comp ((restrBonds Sb).comp ((x • ContinuousLinearMap.id ℂ _ + Aop).comp (restrBonds Sb))) =
        restrBonds Sb ∧
      Inv = (restrBonds Sb).comp (Inv.comp (restrBonds Sb)) ∧
      IsWalkExpansion (fun (w : ParIdx ω₁ ωΘ) Φ => ((hMul (hbar w.1.1.1)).comp ((Γ w.1.1.1 Φ).comp
        (hMul (hbar w.1.1.1)))).comp (w.1.2.foldr (fun (k : ErrIdx ω Isq rs) T => ((errOp (Aι k.1.1 Φ) (hbar k.1.2.1.1)
          (Ssq k.1.2.1.1) k.1.2.2).comp ((Γ k.1.2.1.1 Φ).comp (hMul (hbar k.1.2.1.1)))).comp T)
            (ContinuousLinearMap.id ℂ _))) Φ Inv := by
  have hRM := L_le_RM (S := S) hR
  have hκ := dataKind_isBlockNorm (N := N) S hRM
  -- `𝒜 = Σ_ι𝒜_ι` in the operator norm
  have hs := family_clm_summable hRM hδ0 hA Φ hΦ
  have hAeq : ∑' ι, Aι ι Φ = Aop := ContinuousLinearMap.ext fun f =>
    ((ContinuousLinearMap.apply ℂ _ f).hasSum hs.hasSum).unique (hexp f)
  have hAs : HasSum (fun ι => Aι ι Φ) Aop := hAeq ▸ hs.hasSum
  -- `Θ` and its expansion
  obtain ⟨Θop, hΘop⟩ : ∃ Θop : Dat, Θop = -(∑ d : {sq : Cube S hM hR // (toDomainsDirichlet S hM hR hD).InD sq},
      ((hMul (hbar d.1)).comp ((restrBonds (Ssq d.1)).comp ((∑' ι : ↥(Isq d.1)ᶜ, Aι ι.1 Φ).comp
        (restrBonds (Ssq d.1)))) + ((Aop.comp (hMul (hbar d.1))) - (hMul (hbar d.1)).comp Aop)).comp
          ((Γ d.1 Φ).comp (hMul (hbar d.1)))) := ⟨_, rfl⟩
  have hΘexp : IsWalkExpansion (fun (k : ErrIdx ω Isq rs) Φ =>
      (errOp (Aι k.1.1 Φ) (hbar k.1.2.1.1) (Ssq k.1.2.1.1) k.1.2.2).comp
      ((Γ k.1.2.1.1 Φ).comp (hMul (hbar k.1.2.1.1)))) Φ Θop := fun f => by
    have h := theta_hasSum hRM ω b Aι hA rs Ssq Isq hbar Γ ω₁ hfirst₁ hF2 Φ hΦ Aop hAs
      (fun f => family_summable hΘ hκ hκ (by linarith) Φ hΦ f) f
    rw [hΘop]
    simpa [ContinuousLinearMap.sum_apply] using h
  -- the chains: `(I - Θ)⁻¹`
  have e4 : θ / 2 / 2 = θ / 4 := by ring
  obtain ⟨Inv', hR1, hL1, hexpC⟩ := chain_expansion hΘ hκ (half_pos hθ) (by rw [e4]; exact hr2) hsep
    (by rw [e4]; exact hsmall) Φ Θop hΦ hΘexp
  -- notation
  obtain ⟨C0, hC0⟩ : ∃ C0 : Dat, C0 = ∑ d : {sq : Cube S hM hR // (toDomainsDirichlet S hM hR hD).InD sq},
      hMul (hbar d.1) * (Γ d.1 Φ * hMul (hbar d.1)) := ⟨_, rfl⟩
  obtain ⟨RS, hRS⟩ : ∃ RS : Dat, RS = restrBonds Sb := ⟨_, rfl⟩
  -- `1_Sh̄_□ = h̄_□1_{S_□}`, and `Γ_□` lies between the restrictions to `S_□`
  have hh : ∀ d, RS * hMul (hbar d) = hMul (hbar d) * restrBonds (Ssq d) ∧
      hMul (hbar d) * RS = hMul (hbar d) * restrBonds (Ssq d) ∧
      restrBonds (Ssq d) * hMul (hbar d) = hMul (hbar d) * restrBonds (Ssq d) := fun d => by
    rw [hRS]; exact restr_hMul_eq _ (hSsq d) (hhv d)
  have hRR : ∀ d, restrBonds (N := N) (Ssq d) * restrBonds (Ssq d) = restrBonds (Ssq d) := fun d =>
    (restr_restr subset_rfl).1
  have hΓR : ∀ d : {sq : Cube S hM hR // (toDomainsDirichlet S hM hR hD).InD sq},
      Γ d.1 Φ * restrBonds (Ssq d.1) = Γ d.1 Φ := fun d => (hΓ d).2.2.symm
  have hRΓ : ∀ d : {sq : Cube S hM hR // (toDomainsDirichlet S hM hR hD).InD sq},
      restrBonds (Ssq d.1) * Γ d.1 Φ = Γ d.1 Φ := fun d => by
    obtain ⟨hFΓ, hΓF, -⟩ := hΓ d
    calc restrBonds (Ssq d.1) * Γ d.1 Φ = (Γ d.1 Φ).comp ((restrBonds (Ssq d.1)).comp
          ((x • ContinuousLinearMap.id ℂ _ + ∑' ι : Isq d.1, Aι ι.1 Φ).comp (restrBonds (Ssq d.1)))) *
            Γ d.1 Φ := by rw [hΓF]
      _ = Γ d.1 Φ * (((restrBonds (Ssq d.1)).comp ((x • ContinuousLinearMap.id ℂ _ +
            ∑' ι : Isq d.1, Aι ι.1 Φ).comp (restrBonds (Ssq d.1)))).comp (Γ d.1 Φ)) := rfl
      _ = Γ d.1 Φ := by rw [hFΓ]; exact hΓR d
  have hΓh : ∀ d : {sq : Cube S hM hR // (toDomainsDirichlet S hM hR hD).InD sq},
      Γ d.1 Φ * hMul (hbar d.1) * RS = Γ d.1 Φ * hMul (hbar d.1) := fun d => by
    rw [mul_assoc, (hh d.1).2.1, ← (hh d.1).2.2, ← mul_assoc, hΓR]
  have hRSRS : RS * RS = RS := by rw [hRS]; exact (restr_restr subset_rfl).1
  have hRSC0 : RS * C0 = C0 := by
    rw [hC0, Finset.mul_sum]
    exact Finset.sum_congr rfl fun d _ => by
      show RS * (hMul (hbar d.1) * (Γ d.1 Φ * hMul (hbar d.1))) = _
      rw [← mul_assoc, (hh d.1).1, mul_assoc, ← mul_assoc (restrBonds (Ssq d.1)), hRΓ]
  have hC0RS : C0 * RS = C0 := by
    rw [hC0, Finset.sum_mul]
    exact Finset.sum_congr rfl fun d _ => by
      show hMul (hbar d.1) * (Γ d.1 Φ * hMul (hbar d.1)) * RS = _
      rw [mul_assoc, hΓh]
  have hΘRS : Θop * RS = Θop := by
    have hf : ∀ (d : {sq : Cube S hM hR // (toDomainsDirichlet S hM hR hD).InD sq}) (f : LBond S → Mat),
        Γ d.1 Φ (hMul (hbar d.1) (RS f)) = Γ d.1 Φ (hMul (hbar d.1) f) := fun d f => by
      have := congrArg (fun T : Dat => T f) (hΓh d)
      simpa using this
    ext1 f
    rw [hΘop]
    simp only [ContinuousLinearMap.mul_apply, ContinuousLinearMap.neg_apply, ContinuousLinearMap.sum_apply,
      ContinuousLinearMap.comp_apply, hf]
  -- `1_S(x + 𝒜)C₀ = 1_S(1 - Θ)`
  have hsplit : ∀ d : {sq : Cube S hM hR // (toDomainsDirichlet S hM hR hD).InD sq},
      Aop = (∑' ι : Isq d.1, Aι ι.1 Φ) + ∑' ι : ↥(Isq d.1)ᶜ, Aι ι.1 Φ := fun d => by
    rw [← hAeq]
    exact (Summable.tsum_add_tsum_compl (f := fun ι => Aι ι Φ) (s := Isq d.1) (hs.subtype _)
      (hs.subtype _)).symm
  have hstep : ∀ d : {sq : Cube S hM hR // (toDomainsDirichlet S hM hR hD).InD sq},
      RS * ((x • 1 + Aop) * (hMul (hbar d.1) * (Γ d.1 Φ * hMul (hbar d.1)))) =
        RS * (hMul (hbar d.1) * hMul (hbar d.1)) + RS * ((hMul (hbar d.1) * (restrBonds (Ssq d.1) *
          ((∑' ι : ↥(Isq d.1)ᶜ, Aι ι.1 Φ) * restrBonds (Ssq d.1))) + (Aop * hMul (hbar d.1) -
            hMul (hbar d.1) * Aop)) * (Γ d.1 Φ * hMul (hbar d.1))) := fun d => by
    refine parametrix_step _ _ _ _ _ _ _ _ ?_ (hsplit d) (hh d.1).1 (hRR d.1) (hRΓ d) (hΓ d).1
    ext1 f
    simp only [ContinuousLinearMap.mul_apply, ContinuousLinearMap.smul_apply, ContinuousLinearMap.one_apply,
      map_smul]
  have hsq : ∑ d : {sq : Cube S hM hR // (toDomainsDirichlet S hM hR hD).InD sq},
      RS * (hMul (hbar d.1) * hMul (hbar d.1)) = RS := by
    rw [hRS]
    exact restr_sum_hMul_sq (N := N) (D := {sq : Cube S hM hR // (toDomainsDirichlet S hM hR hD).InD sq})
      (fun d => hbar d.1) Sb hsum
  have hid : RS * ((x • 1 + Aop) * C0) = RS * (1 - Θop) := by
    rw [hC0, Finset.mul_sum, Finset.mul_sum, Finset.sum_congr rfl fun d _ => hstep d, Finset.sum_add_distrib, hsq,
      ← Finset.mul_sum, mul_sub, mul_one, hΘop, mul_neg, sub_neg_eq_add]
    rfl
  -- the inverse `C₀(I - Θ)⁻¹`
  have hR1' : (1 - Θop) * Inv' = 1 := hR1
  have hL1' : Inv' * (1 - Θop) = 1 := hL1
  obtain ⟨X, hX⟩ : ∃ X : Dat, X = RS * ((x • 1 + Aop) * RS) := ⟨_, rfl⟩
  have hXC0 : X * C0 = RS * (1 - Θop) := by
    rw [hX, mul_assoc, mul_assoc, hRSC0, hid]
  have hright : X * (C0 * Inv') = RS := by rw [← mul_assoc, hXC0, mul_assoc, hR1', mul_one]
  have hInvRS : C0 * Inv' * RS = C0 * Inv' := by
    have e : Inv' = 1 + Inv' * Θop := by
      have := hL1'
      rw [mul_sub, mul_one] at this
      rw [← this]; abel
    calc C0 * Inv' * RS = C0 * (1 + Inv' * Θop) * RS := by rw [← e]
      _ = C0 * RS + C0 * Inv' * (Θop * RS) := by noncomm_ring
      _ = C0 * (1 + Inv' * Θop) := by rw [hC0RS, hΘRS]; noncomm_ring
      _ = C0 * Inv' := by rw [← e]
  have hXl : RS * X = X := by rw [hX, ← mul_assoc, hRSRS]
  have hXr : X * RS = X := by rw [hX, mul_assoc, mul_assoc, hRSRS]
  have hYl : RS * (C0 * Inv') = C0 * Inv' := by rw [← mul_assoc, hRSC0]
  have hleft := left_of_right X (C0 * Inv') RS hRSRS hXl hXr hYl hInvRS hright
  refine ⟨C0 * Inv', ?_, ?_, ?_, ?_⟩
  · rw [← hRS]
    have h := hright
    rw [hX] at h
    exact h
  · rw [← hRS]
    have h := hleft
    rw [hX] at h
    exact h
  · rw [← hRS]
    show C0 * Inv' = RS * (C0 * Inv' * RS)
    rw [hInvRS, hYl]
  · -- the expansion: `C₀ + C₀((I - Θ)⁻¹ - I)`
    intro f
    have hnn : ∀ U f y, 0 ≤ (dataKind (N := N) S).blk U f y := dataKind_blk_nonneg S
    have hch := chain_family hΘ hκ (half_pos hθ) (by rw [e4]; exact hr2) hsep (by rw [e4]; exact hsmall)
    rw [e4] at hch
    have hp0 : 4 * |((0 : ℤ) : ℝ)| * Real.log S.L ≤ θ / 4 * ((S.R * S.L ^ S.mM : ℕ) : ℝ) := by
      rw [Int.cast_zero, abs_zero, mul_zero, zero_mul]
      exact mul_nonneg (by linarith) (Nat.cast_nonneg _)
    have hexp0 : IsWalkExpansion (fun (sq : {sq : Cube S hM hR // (toDomainsDirichlet S hM hR hD).InD sq}) Φ =>
        (hMul (hbar sq.1)).comp ((Γ sq.1 Φ).comp (hMul (hbar sq.1)))) Φ C0 :=
      fun g => by
        rw [hC0, ContinuousLinearMap.sum_apply]
        exact hasSum_fintype _
    have hprod := prod_expansion hsep (hF1.mono_rate hnn (show θ / 4 ≤ θ by linarith)) hch hκ hκ hκ
      (by positivity) hr1 hp0 Φ C0 (Inv' - ContinuousLinearMap.id ℂ _) hΦ hexp0 hexpC f
    obtain ⟨e, he⟩ : ∃ e : _ ⊕ ParProdIdx ω₁ ωΘ ≃ ParIdx ω₁ ωΘ, ⇑e = parSplit ω₁ ωΘ :=
      ⟨Equiv.ofBijective _ (parSplit_bijective ω₁ ωΘ), rfl⟩
    have e2 : C0 f + C0.comp (Inv' - ContinuousLinearMap.id ℂ (LBond S → Mat)) f = (C0 * Inv') f := by
      show C0 f + C0 ((Inv' - ContinuousLinearMap.id ℂ (LBond S → Mat)) f) = C0 (Inv' f)
      rw [ContinuousLinearMap.sub_apply, map_sub, ContinuousLinearMap.id_apply]
      abel
    refine (e.hasSum_iff).mp ?_
    rw [he, ← e2]
    refine HasSum.sum ?_ ?_
    · exact hexp0 f
    · exact hprod

end WalkFamilies
end CoreLean

end
