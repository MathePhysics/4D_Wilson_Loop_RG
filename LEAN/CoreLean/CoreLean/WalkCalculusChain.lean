module

public import CoreLean.WalkCalculusII
public import CoreLean.WalkCalculusStatementT
public import CoreLean.WalkProductSetup
public import CoreLean.WalkProductI

@[expose] public section

/-! # `lem:walk-calculus`(ii): the composed walk and (W1) of a product of `n` factors

BALABAN_CORE.tex, l. 9838–9849, proof l. 9848–9853. `chainWalkS`: the walk of `m + 1` linked walks, their cubes in
their order (`chainWalkS_cubes`, `chainWalkS_X`, first and last cubes). `chainS_bound`: the product
`A₀K₀A₁⋯K_mA_{m+1}` of operators `K_i` with (W1) at a configuration and of maps `A_i` which do not increase the block
norms (the restrictions `1_{Y_i}` and the identity) has (W1) with the composed walk, the number
`(c₁(¼, δ)L^S)^mΠb_i`, the exponent `Σp_i`, and the rate `δ/2`, when the partial sums of the exponents from the right
are at most `S` in absolute value: the factors are added on the left (`prepend_boundW`). -/

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace WalkFamilies

open Lattices SeqDom SequenceAverages WalkBridge WalkLocal PartitionUnity

variable {N : ℕ} {S : SeqDom} {hM : 12 ≤ S.L ^ S.mM} {hR : 12 * S.L ≤ S.R}
variable {ΩD : Set (Tor (ellT S.L S.mT))} {hD : GridDirichlet S hM hR ΩD} {RW : ℕ}

/-- **The walk of `m + 1` linked walks** `ω₀, …, ω_m` (their cubes in their order), with its first cube that of `ω₀`. -/
def chainWalkS : (m : ℕ) → (w : Fin (m + 1) → RWalk hD RW) → (∀ i : Fin m, (w i.castSucc).Linked (w i.succ)) →
    {ω : RWalk hD RW // ω.first = (w 0).first}
  | 0, w, _ => ⟨w 0, rfl⟩
  | m + 1, w, h =>
    let t := chainWalkS m (fun i => w i.succ) (fun i => h i.succ)
    ⟨(w 0).append t.1 (by
        obtain ⟨y, hy1, hy2⟩ := h 0
        refine ⟨y.1, hy1, ?_⟩
        rw [t.2]
        exact hy2), RWalk.append_first _ _ _⟩

lemma chainWalkS_zero (w : Fin 1 → RWalk hD RW) (h) : (chainWalkS 0 w h).1 = w 0 := rfl

lemma chainLink (m : ℕ) (w : Fin (m + 2) → RWalk hD RW) (h : ∀ i : Fin (m + 1), (w i.castSucc).Linked (w i.succ)) :
    (enl (w 0).last.1 ((w 0).last.2 + 4) ∩ enl (chainWalkS m (fun i => w i.succ) (fun i => h i.succ)).1.first.1
      ((chainWalkS m (fun i => w i.succ) (fun i => h i.succ)).1.first.2 + 4)).Nonempty := by
  obtain ⟨y, hy1, hy2⟩ := h 0
  refine ⟨y.1, hy1, ?_⟩
  rw [(chainWalkS m (fun i => w i.succ) (fun i => h i.succ)).2]
  exact hy2

lemma chainWalkS_succ (m : ℕ) (w : Fin (m + 2) → RWalk hD RW) (h) :
    ∃ hl, (chainWalkS (m + 1) w h).1 =
      (w 0).append (chainWalkS m (fun i => w i.succ) (fun i => h i.succ)).1 hl := ⟨chainLink m w h, rfl⟩

lemma chainWalkS_last : ∀ (m : ℕ) (w : Fin (m + 1) → RWalk hD RW) (h),
    (chainWalkS m w h).1.last = (w (Fin.last m)).last
  | 0, w, h => rfl
  | m + 1, w, h => by
    obtain ⟨hl, e⟩ := chainWalkS_succ m w h
    rw [e, RWalk.append_last, chainWalkS_last m]
    rfl

lemma chainWalkS_cubes : ∀ (m : ℕ) (w : Fin (m + 1) → RWalk hD RW) (h),
    (chainWalkS m w h).1.cubes = (List.ofFn fun i => (w i).cubes).flatten
  | 0, w, h => by simp [chainWalkS_zero]
  | m + 1, w, h => by
    obtain ⟨hl, e⟩ := chainWalkS_succ m w h
    rw [e, List.ofFn_succ, List.flatten_cons]
    show (w 0).cubes ++ (chainWalkS m (fun i => w i.succ) (fun i => h i.succ)).1.cubes = _
    rw [chainWalkS_cubes m]

lemma chainWalkS_X : ∀ (m : ℕ) (w : Fin (m + 1) → RWalk hD RW) (h),
    (chainWalkS m w h).1.X = ⋃ i, (w i).X
  | 0, w, h => by
    rw [chainWalkS_zero]
    ext x
    simp only [Set.mem_iUnion]
    exact ⟨fun hx => ⟨0, hx⟩, fun ⟨i, hi⟩ => by rwa [show i = 0 from Fin.ext (Nat.lt_one_iff.mp i.2)] at hi⟩
  | m + 1, w, h => by
    obtain ⟨hl, e⟩ := chainWalkS_succ m w h
    rw [e, RWalk.append_X, chainWalkS_X m]
    ext x
    simp only [Set.mem_union, Set.mem_iUnion]
    constructor
    · rintro (hx | ⟨i, hi⟩)
      · exact ⟨0, hx⟩
      · exact ⟨i.succ, hi⟩
    · rintro ⟨i, hi⟩
      refine Fin.cases (motive := fun i => x ∈ (w i).X → x ∈ (w 0).X ∨ ∃ j : Fin (m + 1), x ∈ (w j.succ).X)
        (fun h0 => Or.inl h0) (fun j hj => Or.inr ⟨j, hj⟩) i hi

open WalkProduct

/-- A larger number in `BoundW`. -/
lemma boundW_mono_b {E₁ E₂ : Type*} {n₁ : E₁ → Bp S → ℝ} {n₂ : E₂ → Bp S → ℝ} (hn : ∀ f y, 0 ≤ n₁ f y)
    {T : E₁ → E₂} {ω : CubeList hD} {b b' : ℝ} (hbb : b ≤ b') {p : ℤ} {δ κ : ℝ} {w : Bp S → ℝ}
    (h : BoundW (retainedCompositionSetting S) (walksB hD) n₁ n₂ T ω b p δ κ w) :
    BoundW (retainedCompositionSetting S) (walksB hD) n₁ n₂ T ω b' p δ κ w := by
  intro f
  refine ⟨(h f).1, fun y hy => ((h f).2 y hy).trans ?_⟩
  refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hbb
    (zpow_pos ((retainedCompositionSetting S).a_pos _) _).le) (Real.exp_pos _).le)
    (Finset.sum_nonneg fun y' _ => mul_nonneg (Real.exp_pos _).le (hn f y'))

/-- The sum over the indices `j ≥ i + 1` of `p` is that over `j ≥ i` of `p ∘ succ`. -/
lemma sum_filter_succ {m : ℕ} (p : Fin (m + 2) → ℤ) (i : Fin (m + 1)) :
    ∑ j ∈ Finset.univ.filter (fun j : Fin (m + 1) => i ≤ j), p j.succ =
      ∑ j ∈ Finset.univ.filter (fun j : Fin (m + 2) => i.succ ≤ j), p j := by
  rw [Finset.sum_filter, Finset.sum_filter]
  conv_rhs => rw [Fin.sum_univ_succ]
  have h0 : ¬ (i.succ ≤ (0 : Fin (m + 2))) := fun h => absurd (Fin.le_zero_iff.mp h) (Fin.succ_ne_zero i)
  rw [if_neg h0, zero_add]
  exact Finset.sum_congr rfl fun j _ => by simp only [Fin.succ_le_succ_iff]

/-- The sum over `j ≥ 1` is the sum of `p ∘ succ`. -/
lemma sum_filter_one {m : ℕ} (p : Fin (m + 2) → ℤ) :
    ∑ j ∈ Finset.univ.filter (fun j : Fin (m + 2) => (1 : Fin (m + 2)) ≤ j), p j = ∑ j : Fin (m + 1), p j.succ := by
  have h := sum_filter_succ p 0
  rw [Fin.succ_zero_eq_one] at h
  rw [← h]
  simp

/-- **(W1) for the product of `m + 1` factors** `A₀K₀A₁⋯K_mA_{m+1}` at a configuration, with the composed walk, the
number `(c₁(¼, δ)L^S)^mΠb_i`, the exponent `Σp_i`, and the rate `δ/2` (core proof of `lem:walk-calculus`(ii)):
the factors are added on the left (`prepend_boundW`), the restrictions do not increase the block norms. -/
theorem chainS_bound {δ Sc : ℝ} (hδ : 0 < δ) (hr1 : (S.toContSeq).r1 (1 / 4) δ ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ))
    (hlog : 4 * Sc * Real.log S.L ≤ δ * ((S.R * S.L ^ S.mM : ℕ) : ℝ))
    (U : Config N (SequenceAverages.N0 S)) : ∀ (m : ℕ) (E : Fin (m + 2) → Type) [∀ i, NormedAddCommGroup (E i)]
    [∀ i, NormedSpace ℂ (E i)] (κ : ∀ i, ObjKind (N := N) (S := S) (E i)) (_hκ : ∀ i f y, 0 ≤ (κ i).blk U f y)
    (A : ∀ i, E i →L[ℂ] E i) (_hA : ∀ i g y, (κ i).blk U (A i g) y ≤ (κ i).blk U g y)
    (K : ∀ i : Fin (m + 1), E i.succ →L[ℂ] E i.castSucc) (w : Fin (m + 1) → RWalk hD RW)
    (hw : ∀ i : Fin m, (w i.castSucc).Linked (w i.succ)) (b : Fin (m + 1) → ℝ) (_hb : ∀ i, 0 ≤ b i)
    (p : Fin (m + 1) → ℤ)
    (_hK : ∀ i, Bound (retainedCompositionSetting S) (walksB hD) ((κ i.succ).blk U) ((κ i.castSucc).blk U) (K i)
      (w i).toCL (b i) (p i) δ 0)
    (_hp : ∀ i : Fin (m + 1), 1 ≤ i.1 →
      |((∑ j ∈ Finset.univ.filter (fun j : Fin (m + 1) => i ≤ j), p j : ℤ) : ℝ)| ≤ Sc),
    BoundW (retainedCompositionSetting S) (walksB hD) ((κ (Fin.last _)).blk U) ((κ 0).blk U)
      (chainComp (m + 1) E A K) (chainWalkS m w hw).1.toCL
      (((S.toContSeq).c1 (1 / 4) δ * (S.L : ℝ) ^ Sc) ^ m * ∏ i, b i) (∑ i, p i) (δ / 2) 0 (fun _ => 0) := by
  have hd : ∀ (l : CubeList hD) (y y' : Bp S), (retainedCompositionSetting S).d y y' ≤ (walksB hD).dw l y y' :=
    fun l y y' => l.dF_le y.1 y'.1
  have hL1 : (1 : ℝ) ≤ S.L := by exact_mod_cast S.Lpos
  have hc1 : 0 ≤ (S.toContSeq).c1 (1 / 4) δ := c1_nonneg _ _
  intro m
  induction m with
  | zero =>
    intro E _ _ κ hκ A hA K w hw b hb p hK hp
    have hB0 := (boundW_zero_iff (fun _ => (0 : ℝ))).2 (hK 0)
    have h1 := BoundW.restrict_right (R := A (Fin.succ 0)) (fun f y => hA _ f y) (hb 0) hB0
    have h2 := BoundW.rate_mono (fun f y => hκ _ f y) hd (hb 0) (δ₂ := δ / 2) (by linarith) h1
    have h3 := BoundW.restrict_left (R := A 0) (fun g y => hA 0 g y) (fun g y => hκ 0 _ y) h2
    have e1 : (((S.toContSeq).c1 (1 / 4) δ * (S.L : ℝ) ^ Sc) ^ 0 * ∏ i, b i) = b 0 := by simp
    have e2 : ∑ i, p i = p 0 := by simp
    rw [e1, e2]
    exact h3
  | succ m ih =>
    intro E _ _ κ hκ A hA K w hw b hb p hK hp
    have hT := ih (fun i => E i.succ) (fun i => κ i.succ) (fun i => hκ i.succ) (fun i => A i.succ)
      (fun i => hA i.succ) (fun i => K i.succ) (fun i => w i.succ) (fun i => hw i.succ) (fun i => b i.succ)
      (fun i => hb i.succ) (fun i => p i.succ) (fun i => hK i.succ) (fun i hi => by
        rw [sum_filter_succ p i]
        exact hp i.succ (by simp))
    have hs1 := hp 1 (by simp)
    rw [sum_filter_one p] at hs1
    have hlogL : 0 ≤ Real.log S.L := Real.log_nonneg hL1
    have hs : 4 * |((∑ i : Fin (m + 1), p i.succ : ℤ) : ℝ)| * Real.log (retainedCompositionSetting S).L ≤
        δ * (retainedCompositionSetting S).RM := by
      show 4 * |((∑ i : Fin (m + 1), p i.succ : ℤ) : ℝ)| * Real.log S.L ≤ δ * ((S.R * S.L ^ S.mM : ℕ) : ℝ)
      nlinarith
    have hcm : 0 ≤ ((S.toContSeq).c1 (1 / 4) δ * (S.L : ℝ) ^ Sc) ^ m * ∏ i : Fin (m + 1), b i.succ :=
      mul_nonneg (pow_nonneg (mul_nonneg hc1 (Real.rpow_nonneg (by linarith) _)) _)
        (Finset.prod_nonneg fun i _ => hb i.succ)
    have hP := prepend_boundW (B := retainedCompositionSetting S) (W := walksB hD)
      (fun f y => hκ (Fin.last _) f y) hd hδ (by linarith : (0 : ℝ) ≤ δ / 2) le_rfl (by linarith)
      (sum_exp_dB_le hδ hr1) (fun _ _ => by simp [(retainedCompositionSetting S).d_nonneg])
      (hb 0) hcm hs (hK 0) hT
    have h3 := BoundW.restrict_left (R := A 0) (fun g y => hA 0 g y) (fun g y => hκ 0 _ y) hP
    obtain ⟨hl, e⟩ := chainWalkS_succ m w hw
    have hw' : (chainWalkS (m + 1) w hw).1.toCL =
        (walksB hD).comp (w 0).toCL (chainWalkS m (fun i => w i.succ) (fun i => hw i.succ)).1.toCL := by
      rw [e, toCL_append]
    have hLs : (S.L : ℝ) ^ |((∑ i : Fin (m + 1), p i.succ : ℤ) : ℝ)| ≤ (S.L : ℝ) ^ Sc :=
      Real.rpow_le_rpow_of_exponent_le hL1 hs1
    have hnum : (S.toContSeq).c1 (1 / 4) δ * (retainedCompositionSetting S).L ^
        |((∑ i : Fin (m + 1), p i.succ : ℤ) : ℝ)| * b 0 *
          (((S.toContSeq).c1 (1 / 4) δ * (S.L : ℝ) ^ Sc) ^ m * ∏ i : Fin (m + 1), b i.succ) ≤
        ((S.toContSeq).c1 (1 / 4) δ * (S.L : ℝ) ^ Sc) ^ (m + 1) * ∏ i, b i := by
      show (S.toContSeq).c1 (1 / 4) δ * (S.L : ℝ) ^ |((∑ i : Fin (m + 1), p i.succ : ℤ) : ℝ)| * b 0 *
          (((S.toContSeq).c1 (1 / 4) δ * (S.L : ℝ) ^ Sc) ^ m * ∏ i : Fin (m + 1), b i.succ) ≤ _
      conv_rhs => rw [Fin.prod_univ_succ, pow_succ]
      have hX : (S.toContSeq).c1 (1 / 4) δ * (S.L : ℝ) ^ |((∑ i : Fin (m + 1), p i.succ : ℤ) : ℝ)| ≤
          (S.toContSeq).c1 (1 / 4) δ * (S.L : ℝ) ^ Sc := mul_le_mul_of_nonneg_left hLs hc1
      have hY := mul_le_mul_of_nonneg_right hX (mul_nonneg (hb 0) hcm)
      calc _ = (S.toContSeq).c1 (1 / 4) δ * (S.L : ℝ) ^ |((∑ i : Fin (m + 1), p i.succ : ℤ) : ℝ)| *
              (b 0 * (((S.toContSeq).c1 (1 / 4) δ * (S.L : ℝ) ^ Sc) ^ m * ∏ i : Fin (m + 1), b i.succ)) := by
            ring
        _ ≤ (S.toContSeq).c1 (1 / 4) δ * (S.L : ℝ) ^ Sc *
              (b 0 * (((S.toContSeq).c1 (1 / 4) δ * (S.L : ℝ) ^ Sc) ^ m * ∏ i : Fin (m + 1), b i.succ)) := hY
        _ = _ := by ring
    have e2 : ∑ i, p i = p 0 + ∑ i : Fin (m + 1), p i.succ := Fin.sum_univ_succ p
    rw [hw', e2]
    exact boundW_mono_b (fun f y => hκ (Fin.last _) f y) hnum h3

end WalkFamilies
end CoreLean

end
