module

public import CoreLean.CubeDirection
public import CoreLean.CubeInner
public import CoreLean.SS4a
public import CoreLean.LocalUnitsProof

@[expose] public section

/-! # `prop:cube-gauge`, CG4f: the Hölder bound of `∇𝔥` on `□^{∼4}`

Proof of `prop:cube-gauge`, "The data and the form": "Two sites of `□^{∼4}` at a distance of at most `a_{n+1}` lie in the
layer `n + 1` of `𝖲`. [...] Its part (iii), with the exponential bounded by `1`, bounds the Hölder quotient of the first
differences of `K(s)` between them, in the unit `a_{n+1}` and for `β ≤ β_b`, by `C_K‖B''‖_∞ ≤ C_Kε`; the same bound holds
for `𝔥`."

The form of the cube's chart at a deviation `B` is `𝔥 = φ(B − E(B)) + 𝒳(B)`, `φ` the comparison solution at the trivial
configuration and `𝒳(B)` the exterior form, which vanishes on the bonds of the inner domain (`exteriorForm_inner`). A term
of the Hölder number of `∇𝔥` on `□^{∼4}` at the scale `n + 1` is formed from two sites `x ≠ x'` whose box (the pairs of
`holderGradOn`) lies in `□^{∼4}`, so that `x, x' ∈ □^{∼4}` (`pairBox_offset` at the offset `0`), both of the scale `n + 1`
(`sc_cube4`); the gradients there read `𝔥` at `x, x', x + a₀e_μ, x' + a₀e_μ`, whose bonds lie in the inner domain
(`cube_inner`), so that they are the gradients of `φ(B − E(B))`. The bound is then `comparison_holder` with
`b = B − E(B)`, `‖b‖_∞ ≤ ‖B‖_∞` (`cube_holder`).
* `exteriorForm_inner`, `norm_sub_exterior_le`, `cube_holder`. -/

open Set
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace RetainedSmallField

open Lattices SeqDom SequenceAverages SequenceIndex SequenceOperators LatticePaths PairConcrete
  RetainedVariational RetainedGauge WalkLocal StepCubes BlockFormDirichlet Transports

variable {N : ℕ} [NeZero N] {G : GaugeGroup N}
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

/-- The exterior form vanishes on the bonds of the inner domain. -/
theorem exteriorForm_inner {T : SeqDom} (W : Set (Site (SequenceAverages.N0 T))) (Ω : Set (Tor (ellT T.L T.mT)))
    (hΩ : T.IsWide Ω) (B : LBond T → Mat) (i : Fin 4) (y : Site (SequenceAverages.N0 T))
    (hy : y ∈ bondsOf (T.ef ⁻¹' Ω) i) : retainedSupportExteriorForm (N := N) W Ω hΩ B i y = 0 := by
  unfold retainedSupportExteriorForm
  rw [dif_neg (fun h => h.2 hy)]

/-- `‖B − E(B)‖_∞ ≤ ‖B‖_∞` and `B − E(B)` has values in `𝔤^c` if `B` has. -/
theorem norm_sub_exterior_le {T : SeqDom} (hG : G.LieInput) (W : Set (Site (SequenceAverages.N0 T)))
    (Ω : Set (Tor (ellT T.L T.mT))) (B : LBond T → Mat) (hB : ∀ c, B c ∈ G.lieC) :
    ‖B - retainedSupportExteriorData W Ω B‖ ≤ ‖B‖ ∧ ∀ c, (B - retainedSupportExteriorData W Ω B) c ∈ G.lieC := by
  classical
  have hc : ∀ c, (B - retainedSupportExteriorData W Ω B) c = 0 ∨ (B - retainedSupportExteriorData W Ω B) c = B c :=
    fun c => by
      simp only [Pi.sub_apply, retainedSupportExteriorData]
      split_ifs
      · exact Or.inl (sub_self _)
      · exact Or.inr (sub_zero _)
  refine ⟨(pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun c => ?_, fun c => ?_⟩
  · rcases hc c with h | h
    · rw [h, norm_zero]; exact norm_nonneg _
    · rw [h]; exact norm_le_pi_norm B c
  · rcases hc c with h | h
    · rw [h]; exact (G.lieCSubmodule hG).zero_mem
    · rw [h]; exact hB c

variable (S : SeqDom)

/-- **The Hölder bound of `∇𝔥` on `□^{∼4}`** (see the module documentation). -/
theorem cube_holder (G : GaugeGroup N) (hG : G.LieInput) (R₀ : SeqDom) (P₀ : DerivedConstants hG R₀.L)
    (hP₀ : P₀.Good) (Q : PairSetting hG S) (hSL : S.L = R₀.L) (hSame : Q.P.SameNumbers P₀)
    (hM : 2 * (27 + S.L) * S.L ^ Q.mc ≤ S.L ^ S.mM) (h10 : 10 * S.L ^ S.mM < S.L ^ S.mT)
    {n : ℕ} (hn : n + 1 ≤ S.k) (k : Fin 4 → Fin (stepQ S n))
    (hΩ : (cubeT S Q n hn k).IsWide (cubeΩ S Q n hn k))
    (D : Form1 N (SequenceAverages.N0 (cubeT S Q n hn k)) →
      retainedLayerBonds (cubeT S Q n hn k) (cubeΩ S Q n hn k) → Mat)
    (F₀ : lieForms (n := SequenceAverages.N0 (cubeT S Q n hn k)) hG →
      Form1 N (SequenceAverages.N0 (cubeT S Q n hn k)))
    (hInner : RetainedSupportedInnerBackgroundAt (S := cubeT S Q n hn k) hG (cubeΩ S Q n hn k)
      (supportedConfigValue (cubeT S Q n hn k) (SeqDom.ef (cubeT S Q n hn k) ⁻¹' cube0 S n k)
        (cubeOne S Q n hn k))
      (cubeV0 S Q n hn k) D F₀ (Q.P.C_d * cubeEps S Q) Q.P.δ Q.P.βb Q.P.B₆ Q.P.B₆')
    (B : LBond (cubeT S Q n hn k) → Mat) (hB : ∀ c, B c ∈ G.lieC) (hBr : ‖B‖ ≤ Q.P.C_d * cubeEps S Q)
    (β : ℝ) (hβ0 : 0 ≤ β) (hβ : β ≤ Q.P.βb) :
    sp S.L S.k (n + 1) ^ 2 * holderGradOn S (cube4 S n k) (n + 1) (fun _ _ => 1) β
        (retainedSupportMovedForm (S := cubeT S Q n hn k) hG (SeqDom.ef (cubeT S Q n hn k) ⁻¹' cube0 S n k)
          (cubeΩ S Q n hn k) hΩ (supportedConfigValue (cubeT S Q n hn k) (SeqDom.ef (cubeT S Q n hn k) ⁻¹' cube0 S n k)
            (cubeOne S Q n hn k))
          (cubeV0 S Q n hn k) D F₀ B) ≤
      768 * (S.L : ℝ) ^ 3 * Q.P.B₆' * (2 ^ 15 * (S.L : ℝ) ^ 2 + 1) *
        ((cubeT S Q n hn k).toContSeq).c1 (1 / 2) Q.P.δ * ‖B‖ := by
  classical
  have hone : supportedConfigValue (cubeT S Q n hn k) (SeqDom.ef (cubeT S Q n hn k) ⁻¹' cube0 S n k)
      (cubeOne S Q n hn k) = RelativeAverage.oneC := supportedConfigValue_baseOne _ _
  rw [hone] at hInner ⊢
  set φ := retainedSupportedComparisonSolution (S := cubeT S Q n hn k) hG (cubeΩ S Q n hn k) RelativeAverage.oneC (cubeV0 S Q n hn k) D F₀
    with hφ
  set b := B - retainedSupportExteriorData (SeqDom.ef (cubeT S Q n hn k) ⁻¹' cube0 S n k) (cubeΩ S Q n hn k) B
    with hbdef
  obtain ⟨hbn, hbl⟩ := norm_sub_exterior_le hG (SeqDom.ef (cubeT S Q n hn k) ⁻¹' cube0 S n k) (cubeΩ S Q n hn k) B hB
  have hsp := Lattices.sp_pos (k := S.k) S.Lpos (n + 1)
  have hsp2 : 0 < sp S.L S.k (n + 1) ^ 2 := by positivity
  have hC0 : 0 ≤ 768 * (S.L : ℝ) ^ 3 * Q.P.B₆' * (2 ^ 15 * (S.L : ℝ) ^ 2 + 1) *
      ((cubeT S Q n hn k).toContSeq).c1 (1 / 2) Q.P.δ * ‖B‖ := by
    have := Q.P.B₆'_nonneg
    unfold Summation.ContSeq.c1
    positivity
  rw [mul_comm, ← le_div_iff₀ hsp2]
  refine (holderNormOn_le_iff (div_nonneg hC0 hsp2.le)).2 fun i x x' γ hP hne hd hγ => ?_
  rw [le_div_iff₀ hsp2]
  -- `x` and `x'` lie in `□^{∼4}`
  have hN0 : 4 * Blocks.d1 x x' < SequenceAverages.N0 S := by
    refine lt_of_le_of_lt (Nat.mul_le_mul_left 4 hd) (lt_of_lt_of_eq ?_ (SequenceAverages.N0_eq S).symm)
    have h1 : S.L ^ (n + 1) ≤ S.L ^ S.k := Nat.pow_le_pow_right S.Lpos hn
    have h2 : 10 ≤ S.L ^ S.mT := by
      have := Nat.one_le_pow S.mM S.L S.Lpos; omega
    have h3 : S.L ^ (S.mT + S.k) = S.L ^ S.mT * S.L ^ S.k := pow_add _ _ _
    have h4 : 1 ≤ S.L ^ S.k := Nat.one_le_pow _ _ S.Lpos
    rw [h3]
    have : 10 * S.L ^ S.k ≤ S.L ^ S.mT * S.L ^ S.k := Nat.mul_le_mul_right _ h2
    omega
  have h0 : (0 : Fin 4 → ℤ) ∈ squareOffsets i.1 i.2 := by simp [squareOffsets]
  have hmem : ∀ p, Blocks.d1 x p + Blocks.d1 p x' = Blocks.d1 x x' → S.ef p ∈ cube4 S n k := fun p hp => by
    have h := pairBox_offset S (squareOffsets_nonempty i.1 i.2) h0 hp hN0
    simp only [Pi.zero_apply, Int.cast_zero] at h
    have e : (p + fun _ => (0 : ZMod (SequenceAverages.N0 S))) = p := by funext; simp
    rw [e] at h
    exact hP h
  have hx : S.ef x ∈ cube4 S n k := hmem x (by rw [Transports.d1_self, zero_add])
  have hx' : S.ef x' ∈ cube4 S n k := hmem x' (by rw [Transports.d1_self, add_zero])
  have hscx : (cubeT S Q n hn k).toDomSeq.sc x = n + 1 := sc_cube4 S Q hn k hM x hx
  have hscx' : (cubeT S Q n hn k).toDomSeq.sc x' = n + 1 := sc_cube4 S Q hn k hM x' hx'
  -- the gradients of `𝔥` at `x` and `x'` are those of `φ(b)`
  have hnear : ∀ y, S.ef y ∈ cube4 S n k → ∀ (μ ν : Fin 4),
      retainedSupportExteriorForm (SeqDom.ef (cubeT S Q n hn k) ⁻¹' cube0 S n k) (cubeΩ S Q n hn k) hΩ B ν y = 0 ∧
      retainedSupportExteriorForm (SeqDom.ef (cubeT S Q n hn k) ⁻¹' cube0 S n k) (cubeΩ S Q n hn k) hΩ B ν
        (y + unit (SequenceAverages.N0 S) μ) = 0 := fun y hy μ ν => by
    have ha := a0_pos S
    have d1 : ∀ z : Site (SequenceAverages.N0 S), ∀ κ, dist (S.ef (z + unit _ κ)) (S.ef z) ≤ a0 S :=
      fun z κ => WalkFamilies.dist_ef_add_unit z κ
    have hin : ∀ z : Site (SequenceAverages.N0 S), dist (S.ef z) (S.ef y) ≤ 2 * a0 S →
        S.ef z ∈ cubeΩ S Q n hn k := fun z hz => cube_inner S Q hn k hM hy hz
    refine ⟨exteriorForm_inner _ _ hΩ B ν y ⟨hin y (by rw [dist_self]; positivity), hin _ ?_⟩,
      exteriorForm_inner _ _ hΩ B ν _ ⟨hin _ ?_, hin _ ?_⟩⟩
    · change dist (S.ef (y + unit (SequenceAverages.N0 S) ν)) (S.ef y) ≤ 2 * a0 S
      linarith only [d1 y ν, ha]
    · change dist (S.ef (y + unit (SequenceAverages.N0 S) μ)) (S.ef y) ≤ 2 * a0 S
      linarith only [d1 y μ, ha]
    · change dist (S.ef (y + unit (SequenceAverages.N0 S) μ + unit (SequenceAverages.N0 S) ν)) (S.ef y) ≤ 2 * a0 S
      linarith only [d1 (y + unit _ μ) ν, d1 y μ, dist_triangle (S.ef (y + unit _ μ + unit _ ν))
        (S.ef (y + unit _ μ)) (S.ef y)]
  set E := retainedSupportExteriorForm (N := N) (SeqDom.ef (cubeT S Q n hn k) ⁻¹' cube0 S n k) (cubeΩ S Q n hn k)
    hΩ B with hE
  set H := retainedSupportMovedForm (S := cubeT S Q n hn k) hG (SeqDom.ef (cubeT S Q n hn k) ⁻¹' cube0 S n k)
    (cubeΩ S Q n hn k) hΩ RelativeAverage.oneC (cubeV0 S Q n hn k) D F₀ B with hH
  have hHE : ∀ ν (z : Site (SequenceAverages.N0 S)), H ν z = φ b ν z + E ν z := fun _ _ => rfl
  have hgrad : ∀ y, S.ef y ∈ cube4 S n k →
      Transports.gradU (aC S) (fun _ _ => 1) H i y = retainedBackgroundGradient RelativeAverage.oneC (φ b) i y :=
    fun y hy => by
    obtain ⟨e1, e2⟩ := hnear y hy i.1 i.2
    have h1 : H i.2 y = φ b i.2 y := by rw [hHE, e1, add_zero]
    have h2 : H i.2 (y + unit (SequenceAverages.N0 S) i.1) = φ b i.2 (y + unit (SequenceAverages.N0 S) i.1) := by
      rw [hHE, e2, add_zero]
    change (aC S)⁻¹ • (Ad (1 : Matˣ) (H i.2 (y + unit (SequenceAverages.N0 S) i.1)) - H i.2 y) =
      (aC S)⁻¹ • (Ad (1 : Matˣ) (φ b i.2 (y + unit (SequenceAverages.N0 S) i.1)) - φ b i.2 y)
    rw [h1, h2]
  -- the bound of `comparison_holder`
  have hpart := cube_partition S Q R₀ P₀ hP₀ hSL hSame hn k
  have hsum := cube_r1_le S Q hn k
  have hdx : Blocks.d1 x x' ≤ (cubeT S Q n hn k).L ^ (cubeT S Q n hn k).toDomSeq.sc x := by
    rw [hscx]; exact hd
  have hCH := comparison_holder (T := cubeT S Q n hn k) hG (cubeΩ S Q n hn k) (cubeV0 S Q n hn k) D F₀ Q.P.δ_pos Q.P.B₆_nonneg
    Q.P.B₆'_nonneg Q.P.βb_lt_one.le hpart hsum hInner b hbl (hbn.trans hBr) x x' hne (hscx.trans hscx'.symm) hdx γ hγ β hβ0 hβ i
  rw [hscx] at hCH
  rw [← hgrad x hx, ← hgrad x' hx'] at hCH
  have hhol : Config.hol (fun _ _ => (1 : Matˣ) : Config N (SequenceAverages.N0 S)) γ = 1 :=
    RelativeAverage.hol_oneC γ
  rw [hhol, Ad_one]
  change ((Blocks.d1 x x' : ℝ) / (S.L : ℝ) ^ (n + 1)) ^ (-β) *
      ‖Transports.gradU (aC S) (fun _ _ => 1) _ i x' - Transports.gradU (aC S) (fun _ _ => 1) _ i x‖ *
        sp S.L S.k (n + 1) ^ 2 ≤ _
  have hb' : 768 * (S.L : ℝ) ^ 3 * Q.P.B₆' * (2 ^ 15 * (S.L : ℝ) ^ 2 + 1) *
      ((cubeT S Q n hn k).toContSeq).c1 (1 / 2) Q.P.δ * ‖b‖ ≤
      768 * (S.L : ℝ) ^ 3 * Q.P.B₆' * (2 ^ 15 * (S.L : ℝ) ^ 2 + 1) *
      ((cubeT S Q n hn k).toContSeq).c1 (1 / 2) Q.P.δ * ‖B‖ := by
    have := Q.P.B₆'_nonneg
    have hc1 : 0 ≤ ((cubeT S Q n hn k).toContSeq).c1 (1 / 2) Q.P.δ := by
      unfold Summation.ContSeq.c1; positivity
    gcongr
  calc ((Blocks.d1 x x' : ℝ) / (S.L : ℝ) ^ (n + 1)) ^ (-β) * ‖Transports.gradU (aC S) (fun _ _ => 1) _ i x' -
        Transports.gradU (aC S) (fun _ _ => 1) _ i x‖ * sp S.L S.k (n + 1) ^ 2
      = sp S.L S.k (n + 1) ^ 2 * ((Blocks.d1 x x' : ℝ) / (S.L : ℝ) ^ (n + 1)) ^ (-β) *
        ‖Transports.gradU (aC S) (fun _ _ => 1) _ i x' - Transports.gradU (aC S) (fun _ _ => 1) _ i x‖ := by ring
    _ ≤ _ := hCH
    _ ≤ _ := hb'

end RetainedSmallField
end CoreLean

end
