module

public import CoreLean.WalkCalculusExp
public import Mathlib.Data.Finset.Fold

@[expose] public section

/-! # `lem:walk-calculus`(ii): the separation of two restrictions

BALABAN_CORE.tex, l. 9843 and the proof l. 9852: "if there are `0 ≤ i < k ≤ n` and `D ≥ 0` such that
`d(y, y') ≥ D` for all points `y ∈ Y_i` and `y' ∈ Y_k`, the same holds with the numbers and the constant multiplied by
`e^{-δD/4}` and with the rate `δ/4`; we split the remaining exponential into two halves". The split is carried by a
weight `e^{-δw/4}` at the first point of the later factors, `w = min(D, d(·, Z_k))` (`sepWeight`): it begins at the
restriction to `Z_k` (`BoundW.of_bound`, or `boundW_of_input` when `k` is the restriction of the inputs), is carried
by the factors at the rate `δ/4` (`prepend_boundW` with `δ' + κ = δ/2`), and at the restriction to `Z_i`, where
`w ≥ D`, it gives the factor `e^{-δD/4}` (`BoundW.drop_weight`). The stages follow the schedule `sepRate`,
`sepKappa`, `sepFac` (`sep_transition`, `chain_bound_sep`). -/

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace WalkFamilies

open Lattices SeqDom SequenceAverages WalkBridge WalkLocal PartitionUnity WalkProduct

variable {N : ℕ} {S : SeqDom} {hM : 12 ≤ S.L ^ S.mM} {hR : 12 * S.L ≤ S.R}
variable {ΩD : Set (Tor (ellT S.L S.mT))} {hD : GridDirichlet S hM hR ΩD} {RW : ℕ}

open Classical in
/-- **The weight of the separation**: `w(y) = min(D, min_{y' ∈ Z}d(y, y'))`. -/
def sepWeight (S : SeqDom) (Z : Set (Bp S)) (D : ℝ) (y : Bp S) : ℝ :=
  (Finset.univ.filter fun y' => y' ∈ Z).fold min D fun y' => S.dF y.1 y'.1

lemma sepWeight_le_dist {Z : Set (Bp S)} {D : ℝ} {y y' : Bp S} (hy' : y' ∈ Z) :
    sepWeight S Z D y ≤ S.dF y.1 y'.1 := by
  classical
  unfold sepWeight
  exact (_root_.Finset.fold_min_le _).mpr (Or.inr ⟨y', Finset.mem_filter.mpr ⟨Finset.mem_univ _, hy'⟩, le_rfl⟩)

lemma sepWeight_nonpos {Z : Set (Bp S)} {D : ℝ} {y : Bp S} (hy : y ∈ Z) : sepWeight S Z D y ≤ 0 :=
  (sepWeight_le_dist hy).trans (le_of_eq (S.dF_self y.1))

lemma sepWeight_ge {Z : Set (Bp S)} {D : ℝ} {y : Bp S} (h : ∀ y' ∈ Z, D ≤ S.dF y.1 y'.1) :
    D ≤ sepWeight S Z D y := by
  classical
  unfold sepWeight
  exact (_root_.Finset.le_fold_min _).mpr ⟨le_rfl, fun y' hy' => h y' (Finset.mem_filter.mp hy').2⟩

lemma sepWeight_lip (Z : Set (Bp S)) {D : ℝ} (hD0 : 0 ≤ D) (x y : Bp S) :
    sepWeight S Z D x ≤ sepWeight S Z D y + (retainedCompositionSetting S).d x y := by
  classical
  have hd : (retainedCompositionSetting S).d x y = S.dF x.1 y.1 := rfl
  rw [hd, ← sub_le_iff_le_add]
  unfold sepWeight
  set s := Finset.univ.filter fun y' : Bp S => y' ∈ Z
  set Fx := s.fold min D (fun y' => S.dF x.1 y'.1)
  have h2 := S.dF_nonneg x.1 y.1
  refine (_root_.Finset.le_fold_min _).mpr ⟨?_, fun y' hy' => ?_⟩
  · have h1 : Fx ≤ D := (_root_.Finset.fold_min_le _).mpr (Or.inl le_rfl)
    linarith
  · have h1 : Fx ≤ S.dF x.1 y'.1 := (_root_.Finset.fold_min_le _).mpr (Or.inr ⟨y', hy', le_rfl⟩)
    have h3 := S.dF_triangle x.1 y.1 y'.1
    linarith

/-- **The weight from a restriction of the inputs**: if the outputs of `R` vanish off `Z` and `w(y) ≤ d(y, y')` for
`y' ∈ Z`, then `K ∘ R` has the weight `e^{-κw}` at the rate `δ' ≤ δ - κ`. -/
lemma boundW_of_input {E₁ E₂ : Type*} {n₁ : E₁ → Bp S → ℝ} {n₂ : E₂ → Bp S → ℝ} (hn : ∀ f y, 0 ≤ n₁ f y)
    {K : E₁ → E₂} {R : E₁ → E₁} (hR : ∀ f y, n₁ (R f) y ≤ n₁ f y) {Z : Set (Bp S)}
    (hRZ : ∀ f y, y ∉ Z → n₁ (R f) y = 0) {ω : CubeList hD} {b : ℝ} (hb : 0 ≤ b) {p : ℤ} {δ δ' κ : ℝ}
    (hκ : 0 ≤ κ) (hδ' : δ' + κ ≤ δ) {w : Bp S → ℝ}
    (hw : ∀ y y', y' ∈ Z → w y ≤ S.dF y.1 y'.1)
    (hK : Bound (retainedCompositionSetting S) (walksB hD) n₁ n₂ K ω b p δ 0) :
    BoundW (retainedCompositionSetting S) (walksB hD) n₁ n₂ (K ∘ R) ω b p δ' κ w := by
  intro f
  refine ⟨(hK (R f)).1, fun y hy => ((hK (R f)).2 y hy).trans ?_⟩
  simp only [zero_mul, add_zero]
  have hterm : ∀ y' ∈ (walksB hD).last ω, Real.exp (-(δ * (walksB hD).dw ω y y')) * n₁ (R f) y' ≤
      Real.exp (-(κ * w y)) * (Real.exp (-(δ' * (walksB hD).dw ω y y')) * n₁ f y') := by
    intro y' _
    by_cases hz : y' ∈ Z
    · have h1 := hw y y' hz
      have h2 := ω.dF_le y.1 y'.1
      have h3 : 0 ≤ ω.dist y.1 y'.1 := (S.dF_nonneg _ _).trans h2
      have he : Real.exp (-(δ * (walksB hD).dw ω y y')) ≤
          Real.exp (-(κ * w y)) * Real.exp (-(δ' * (walksB hD).dw ω y y')) := by
        rw [← Real.exp_add]
        refine Real.exp_le_exp.mpr ?_
        show -(δ * ω.dist y.1 y'.1) ≤ -(κ * w y) + -(δ' * ω.dist y.1 y'.1)
        nlinarith
      calc Real.exp (-(δ * (walksB hD).dw ω y y')) * n₁ (R f) y'
          ≤ (Real.exp (-(κ * w y)) * Real.exp (-(δ' * (walksB hD).dw ω y y'))) * n₁ f y' :=
            mul_le_mul he (hR f y') (hn _ _) (by positivity)
        _ = _ := by ring
    · rw [hRZ f y' hz, mul_zero]
      exact mul_nonneg (Real.exp_pos _).le (mul_nonneg (Real.exp_pos _).le (hn _ _))
  calc b * (retainedCompositionSetting S).a ((retainedCompositionSetting S).j y) ^ p *
        ∑ y' ∈ (walksB hD).last ω, Real.exp (-(δ * (walksB hD).dw ω y y')) * n₁ (R f) y'
      ≤ b * (retainedCompositionSetting S).a ((retainedCompositionSetting S).j y) ^ p *
        ∑ y' ∈ (walksB hD).last ω, Real.exp (-(κ * w y)) *
          (Real.exp (-(δ' * (walksB hD).dw ω y y')) * n₁ f y') :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum hterm)
          (mul_nonneg hb (zpow_pos ((retainedCompositionSetting S).a_pos _) _).le)
    _ = _ := by rw [← Finset.mul_sum]; ring

/-- The rate of the stage `l` of the separation schedule. -/
def sepRate (δ : ℝ) (k l : ℤ) : ℝ := if k < l then δ / 2 else δ / 4

/-- The weight factor of the stage `l`. -/
def sepKappa (δ : ℝ) (i k l : ℤ) : ℝ := if i < l ∧ l ≤ k then δ / 4 else 0

/-- The number factor of the stage `l`. -/
def sepFac (δ D : ℝ) (i l : ℤ) : ℝ := if l ≤ i then Real.exp (-(δ / 4 * D)) else 1

lemma sepRate_shift (δ : ℝ) (k : ℤ) : sepRate δ (k - 1) 0 = sepRate δ k 1 := by
  unfold sepRate; congr 1; exact propext (by omega)

lemma sepKappa_shift (δ : ℝ) (i k : ℤ) : sepKappa δ (i - 1) (k - 1) 0 = sepKappa δ i k 1 := by
  unfold sepKappa; congr 1; exact propext (by omega)

lemma sepFac_shift (δ D : ℝ) (i : ℤ) : sepFac δ D (i - 1) 0 = sepFac δ D i 1 := by
  unfold sepFac; congr 1; exact propext (by omega)

lemma sep_params (δ : ℝ) (hδ : 0 < δ) (i k l : ℤ) :
    0 ≤ sepRate δ k l ∧ 0 ≤ sepKappa δ i k l ∧ sepRate δ k l + sepKappa δ i k l ≤ δ / 2 := by
  unfold sepRate sepKappa
  refine ⟨by split_ifs <;> linarith, by split_ifs <;> linarith, ?_⟩
  split_ifs with h1 h2 <;> first | linarith | omega

lemma sepFac_nonneg (δ D : ℝ) (i l : ℤ) : 0 ≤ sepFac δ D i l := by
  unfold sepFac; split_ifs <;> positivity

/-- **The transition at a stage**: from the parameters of the stage `1` to those of the stage `0`, for an operator
whose outputs vanish off `Z_k` if `k = 0` and off `Z_i` if `i = 0`. -/
lemma sep_transition {E₁ E₂ : Type*} {n₁ : E₁ → Bp S → ℝ} {n₂ : E₂ → Bp S → ℝ} (hn : ∀ f y, 0 ≤ n₁ f y)
    {X : E₁ → E₂} {ω : CubeList hD} {b : ℝ} (hb : 0 ≤ b) {p : ℤ} {δ D : ℝ} (hδ : 0 < δ) (hD0 : 0 ≤ D)
    {i k : ℤ} (hik : i < k) {Zi Zk : Set (Bp S)} (hZ : ∀ y ∈ Zi, ∀ y' ∈ Zk, D ≤ S.dF y.1 y'.1)
    (hXk : k = 0 → ∀ f y, y ∉ Zk → n₂ (X f) y = 0) (hXi : i = 0 → ∀ f y, y ∉ Zi → n₂ (X f) y = 0)
    (hX : BoundW (retainedCompositionSetting S) (walksB hD) n₁ n₂ X ω (sepFac δ D i 1 * b) p (sepRate δ k 1)
      (sepKappa δ i k 1) (sepWeight S Zk D)) :
    BoundW (retainedCompositionSetting S) (walksB hD) n₁ n₂ X ω (sepFac δ D i 0 * b) p (sepRate δ k 0)
      (sepKappa δ i k 0) (sepWeight S Zk D) := by
  have hd : ∀ (l : CubeList hD) (y y' : Bp S), (retainedCompositionSetting S).d y y' ≤ (walksB hD).dw l y y' :=
    fun l y y' => l.dF_le y.1 y'.1
  rcases lt_trichotomy k 0 with hk | hk | hk
  · -- `k < 0`: nothing changes
    have e1 : sepFac δ D i 1 = sepFac δ D i 0 := by unfold sepFac; congr 1; exact propext (by omega)
    have e2 : sepRate δ k 1 = sepRate δ k 0 := by unfold sepRate; congr 1; exact propext (by omega)
    have e3 : sepKappa δ i k 1 = sepKappa δ i k 0 := by unfold sepKappa; congr 1; exact propext (by omega)
    rwa [e1, e2, e3] at hX
  · -- `k = 0`: the weight begins
    have e1 : sepFac δ D i 1 = 1 := by unfold sepFac; rw [if_neg (by omega)]
    have e1' : sepFac δ D i 0 = 1 := by unfold sepFac; rw [if_neg (by omega)]
    have e2 : sepRate δ k 1 = δ / 2 := by unfold sepRate; rw [if_pos (by omega)]
    have e2' : sepRate δ k 0 = δ / 4 := by unfold sepRate; rw [if_neg (by omega)]
    have e3 : sepKappa δ i k 1 = 0 := by unfold sepKappa; rw [if_neg (by omega)]
    have e3' : sepKappa δ i k 0 = δ / 4 := by unfold sepKappa; rw [if_pos (by omega)]
    rw [e1, e2, e3, one_mul] at hX
    rw [e1', e2', e3', one_mul]
    have h1 := BoundW.rate_mono hn hd hb (δ₂ := δ / 4) (by linarith) hX
    refine BoundW.of_bound hb (by linarith) hn (fun f y hy => ?_) ((boundW_zero_iff _).1 h1)
    by_cases hz : y ∈ Zk
    · exact sepWeight_nonpos hz
    · exact absurd (hXk hk f y hz) hy
  · rcases lt_trichotomy i 0 with hi | hi | hi
    · -- `i < 0 < k`: nothing changes
      have e1 : sepFac δ D i 1 = sepFac δ D i 0 := by unfold sepFac; congr 1; exact propext (by omega)
      have e2 : sepRate δ k 1 = sepRate δ k 0 := by unfold sepRate; congr 1; exact propext (by omega)
      have e3 : sepKappa δ i k 1 = sepKappa δ i k 0 := by unfold sepKappa; congr 1; exact propext (by omega)
      rwa [e1, e2, e3] at hX
    · -- `i = 0`: the weight ends with the factor `e^{-δD/4}`
      have e1 : sepFac δ D i 1 = 1 := by unfold sepFac; rw [if_neg (by omega)]
      have e1' : sepFac δ D i 0 = Real.exp (-(δ / 4 * D)) := by unfold sepFac; rw [if_pos (by omega)]
      have e2 : sepRate δ k 1 = sepRate δ k 0 := by unfold sepRate; congr 1; exact propext (by omega)
      have e3 : sepKappa δ i k 1 = δ / 4 := by unfold sepKappa; rw [if_pos (by omega)]
      have e3' : sepKappa δ i k 0 = 0 := by unfold sepKappa; rw [if_neg (by omega)]
      rw [e1, e2, e3, one_mul] at hX
      rw [e1', e3']
      refine (boundW_zero_iff _).2 (BoundW.drop_weight hn hb (by linarith) (fun f y _ hy => ?_) hX)
      by_cases hz : y ∈ Zi
      · exact sepWeight_ge fun y' hy' => hZ y hz y' hy'
      · exact absurd (hXi hi f y hz) hy
    · -- `0 < i`: nothing changes
      have e1 : sepFac δ D i 1 = sepFac δ D i 0 := by unfold sepFac; congr 1; exact propext (by omega)
      have e2 : sepRate δ k 1 = sepRate δ k 0 := by unfold sepRate; congr 1; exact propext (by omega)
      have e3 : sepKappa δ i k 1 = sepKappa δ i k 0 := by unfold sepKappa; congr 1; exact propext (by omega)
      rwa [e1, e2, e3] at hX

/-- **(W1) for the product with the separation of `Y_i` and `Y_k`** (`lem:walk-calculus`(ii), the second statement):
along the schedule `sepRate`, `sepKappa`, `sepFac` (the rate `δ/2` right of `k`, the weight `e^{-δw/4}` with
`w = min(D, d(·, Z_k))` from `k` down to `i + 1`, the factor `e^{-δD/4}` from `i` on), the stage `0` has the number
`sepFac·(c₁L^S)^mΠb_i`, the rate `sepRate`, and the weight `sepKappa`. -/
theorem chain_bound_sep {δ Sc D : ℝ} (hδ : 0 < δ) (hr1 : (S.toContSeq).r1 (1 / 4) δ ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ))
    (hlog : 4 * Sc * Real.log S.L ≤ δ * ((S.R * S.L ^ S.mM : ℕ) : ℝ)) (hD0 : 0 ≤ D)
    (U : Config N (SequenceAverages.N0 S)) {Zi Zk : Set (Bp S)} (hZ : ∀ y ∈ Zi, ∀ y' ∈ Zk, D ≤ S.dF y.1 y'.1) :
    ∀ (m : ℕ) (E : Fin (m + 2) → Type) [∀ i, NormedAddCommGroup (E i)]
    [∀ i, NormedSpace ℂ (E i)] (κ : ∀ i, ObjKind (N := N) (S := S) (E i)) (_hκ : ∀ i f y, 0 ≤ (κ i).blk U f y)
    (A : ∀ i, E i →L[ℂ] E i) (_hA : ∀ i g y, (κ i).blk U (A i g) y ≤ (κ i).blk U g y)
    (K : ∀ i : Fin (m + 1), E i.succ →L[ℂ] E i.castSucc) (w : Fin (m + 1) → RWalk hD RW)
    (hw : ∀ i : Fin m, (w i.castSucc).Linked (w i.succ)) (b : Fin (m + 1) → ℝ) (_hb : ∀ i, 0 ≤ b i)
    (p : Fin (m + 1) → ℤ)
    (_hK : ∀ i, Bound (retainedCompositionSetting S) (walksB hD) ((κ i.succ).blk U) ((κ i.castSucc).blk U) (K i)
      (w i).toCL (b i) (p i) δ 0)
    (_hp : ∀ i : Fin (m + 1), 1 ≤ i.1 →
      |((∑ j ∈ Finset.univ.filter (fun j : Fin (m + 1) => i ≤ j), p j : ℤ) : ℝ)| ≤ Sc)
    (i k : ℤ) (_hik : i < k) (_hkm : k ≤ m + 1)
    (_hAk : ∀ l : Fin (m + 2), (l : ℤ) = k → ∀ g y, y ∉ Zk → (κ l).blk U (A l g) y = 0)
    (_hAi : ∀ l : Fin (m + 2), (l : ℤ) = i → ∀ g y, y ∉ Zi → (κ l).blk U (A l g) y = 0),
    BoundW (retainedCompositionSetting S) (walksB hD) ((κ (Fin.last _)).blk U) ((κ 0).blk U)
      (chainComp (m + 1) E A K) (chainWalkS m w hw).1.toCL
      (sepFac δ D i 0 * (((S.toContSeq).c1 (1 / 4) δ * (S.L : ℝ) ^ Sc) ^ m * ∏ j, b j)) (∑ j, p j)
      (sepRate δ k 0) (sepKappa δ i k 0) (sepWeight S Zk D) := by
  have hd : ∀ (l : CubeList hD) (y y' : Bp S), (retainedCompositionSetting S).d y y' ≤ (walksB hD).dw l y y' :=
    fun l y y' => l.dF_le y.1 y'.1
  have hL1 : (1 : ℝ) ≤ S.L := by exact_mod_cast S.Lpos
  have hc1 : 0 ≤ (S.toContSeq).c1 (1 / 4) δ := c1_nonneg _ _
  intro m
  induction m with
  | zero =>
    intro E _ _ κ hκ A hA K w hw b hb p hK hp i k hik hkm hAk hAi
    -- the stage `1`: the last factor and the restriction of the inputs
    have hX1 : BoundW (retainedCompositionSetting S) (walksB hD) ((κ (Fin.last 1)).blk U)
        ((κ (Fin.castSucc 0)).blk U) (K 0 ∘ A (Fin.last 1)) (w 0).toCL (sepFac δ D i 1 * b 0) (p 0)
        (sepRate δ k 1) (sepKappa δ i k 1) (sepWeight S Zk D) := by
      rcases lt_or_eq_of_le hkm with hk | hk
      · have e1 : sepFac δ D i 1 = 1 := by unfold sepFac; rw [if_neg (by omega)]
        have e2 : sepRate δ k 1 = δ / 2 := by unfold sepRate; rw [if_pos (by omega)]
        have e3 : sepKappa δ i k 1 = 0 := by unfold sepKappa; rw [if_neg (by omega)]
        rw [e1, e2, e3, one_mul]
        have h1 := BoundW.restrict_right (R := A (Fin.last 1)) (fun f y => hA _ f y) (hb 0)
          ((boundW_zero_iff (sepWeight S Zk D)).2 (hK 0))
        exact BoundW.rate_mono (fun f y => hκ _ f y) hd (hb 0) (δ₂ := δ / 2) (by linarith) h1
      · have e1 : sepFac δ D i 1 = 1 := by unfold sepFac; rw [if_neg (by omega)]
        have e2 : sepRate δ k 1 = δ / 4 := by unfold sepRate; rw [if_neg (by omega)]
        have e3 : sepKappa δ i k 1 = δ / 4 := by unfold sepKappa; rw [if_pos (by omega)]
        rw [e1, e2, e3, one_mul]
        exact boundW_of_input (fun f y => hκ _ f y) (fun f y => hA _ f y)
          (fun f y hy => hAk (Fin.last 1) (by simp [hk]) f y hy) (hb 0) (by linarith) (by linarith)
          (fun y y' hy' => sepWeight_le_dist hy') (hK 0)
    have h3 := BoundW.restrict_left (R := A 0) (fun g y => hA 0 g y) (fun g y => hκ 0 _ y) hX1
    have h4 := sep_transition (fun f y => hκ _ f y) (hb 0) hδ hD0 hik hZ
      (fun hk0 f y hy => hAk 0 (by simp [hk0]) _ y hy) (fun hi0 f y hy => hAi 0 (by simp [hi0]) _ y hy) h3
    have e1 : (((S.toContSeq).c1 (1 / 4) δ * (S.L : ℝ) ^ Sc) ^ 0 * ∏ j, b j) = b 0 := by simp
    have e2 : ∑ j, p j = p 0 := by simp
    rw [e1, e2]
    exact h4
  | succ m ih =>
    intro E _ _ κ hκ A hA K w hw b hb p hK hp i k hik hkm hAk hAi
    have hT := ih (fun i => E i.succ) (fun i => κ i.succ) (fun i => hκ i.succ) (fun i => A i.succ)
      (fun i => hA i.succ) (fun i => K i.succ) (fun i => w i.succ) (fun i => hw i.succ) (fun i => b i.succ)
      (fun i => hb i.succ) (fun i => p i.succ) (fun i => hK i.succ) (fun i hi => by
        rw [sum_filter_succ p i]
        exact hp i.succ (by simp)) (i - 1) (k - 1) (by omega) (by omega)
      (fun l hl g y hy => hAk l.succ (by simp; omega) g y hy) (fun l hl g y hy => hAi l.succ (by simp; omega) g y hy)
    rw [sepFac_shift, sepRate_shift, sepKappa_shift] at hT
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
    obtain ⟨hr0, hk0, hrk⟩ := sep_params δ hδ i k 1
    have hP := prepend_boundW (B := retainedCompositionSetting S) (W := walksB hD)
      (fun f y => hκ (Fin.last _) f y) hd hδ hr0 hk0 hrk (sum_exp_dB_le hδ hr1) (sepWeight_lip Zk hD0)
      (hb 0) (mul_nonneg (sepFac_nonneg δ D i 1) hcm) hs (hK 0) hT
    obtain ⟨hl, e⟩ := chainWalkS_succ m w hw
    have hw' : (chainWalkS (m + 1) w hw).1.toCL =
        (walksB hD).comp (w 0).toCL (chainWalkS m (fun i => w i.succ) (fun i => hw i.succ)).1.toCL := by
      rw [e, toCL_append]
    have hLs : (S.L : ℝ) ^ |((∑ i : Fin (m + 1), p i.succ : ℤ) : ℝ)| ≤ (S.L : ℝ) ^ Sc :=
      Real.rpow_le_rpow_of_exponent_le hL1 hs1
    have hnum : (S.toContSeq).c1 (1 / 4) δ * (retainedCompositionSetting S).L ^
        |((∑ i : Fin (m + 1), p i.succ : ℤ) : ℝ)| * b 0 *
          (sepFac δ D i 1 * (((S.toContSeq).c1 (1 / 4) δ * (S.L : ℝ) ^ Sc) ^ m * ∏ i : Fin (m + 1), b i.succ)) ≤
        sepFac δ D i 1 * (((S.toContSeq).c1 (1 / 4) δ * (S.L : ℝ) ^ Sc) ^ (m + 1) * ∏ i, b i) := by
      show (S.toContSeq).c1 (1 / 4) δ * (S.L : ℝ) ^ |((∑ i : Fin (m + 1), p i.succ : ℤ) : ℝ)| * b 0 *
          (sepFac δ D i 1 * (((S.toContSeq).c1 (1 / 4) δ * (S.L : ℝ) ^ Sc) ^ m * ∏ i : Fin (m + 1), b i.succ)) ≤ _
      conv_rhs => rw [Fin.prod_univ_succ, pow_succ]
      have hX : (S.toContSeq).c1 (1 / 4) δ * (S.L : ℝ) ^ |((∑ i : Fin (m + 1), p i.succ : ℤ) : ℝ)| ≤
          (S.toContSeq).c1 (1 / 4) δ * (S.L : ℝ) ^ Sc := mul_le_mul_of_nonneg_left hLs hc1
      have hY := mul_le_mul_of_nonneg_right hX (mul_nonneg (hb 0) (mul_nonneg (sepFac_nonneg δ D i 1) hcm))
      calc _ = (S.toContSeq).c1 (1 / 4) δ * (S.L : ℝ) ^ |((∑ i : Fin (m + 1), p i.succ : ℤ) : ℝ)| *
              (b 0 * (sepFac δ D i 1 * (((S.toContSeq).c1 (1 / 4) δ * (S.L : ℝ) ^ Sc) ^ m *
                ∏ i : Fin (m + 1), b i.succ))) := by ring
        _ ≤ (S.toContSeq).c1 (1 / 4) δ * (S.L : ℝ) ^ Sc *
              (b 0 * (sepFac δ D i 1 * (((S.toContSeq).c1 (1 / 4) δ * (S.L : ℝ) ^ Sc) ^ m *
                ∏ i : Fin (m + 1), b i.succ))) := hY
        _ = _ := by ring
    have hP' := boundW_mono_b (fun f y => hκ (Fin.last _) f y) hnum hP
    have h3 := BoundW.restrict_left (R := A 0) (fun g y => hA 0 g y) (fun g y => hκ 0 _ y) hP'
    have e2 : ∑ i, p i = p 0 + ∑ i : Fin (m + 1), p i.succ := Fin.sum_univ_succ p
    rw [hw', e2]
    exact sep_transition (fun f y => hκ _ f y) (mul_nonneg (pow_nonneg (mul_nonneg hc1
      (Real.rpow_nonneg (by linarith) _)) _) (Finset.prod_nonneg fun i _ => hb i)) hδ hD0 hik hZ
      (fun hk0 f y hy => hAk 0 (by simp [hk0]) _ y hy) (fun hi0 f y hy => hAi 0 (by simp [hi0]) _ y hy) h3

end WalkFamilies
end CoreLean

end
