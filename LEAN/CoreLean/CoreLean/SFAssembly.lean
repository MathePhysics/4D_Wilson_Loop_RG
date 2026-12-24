/-
`thm:small-field` on the torus: the hypotheses of the torus theorems from `M ≥ M_sf`, `R ≥ R_sf = 21L`, and
`α₁ ≤ a_sf` (BALABAN_CORE.tex, `thm:small-field`, in the order of choices).

The rates are `δ₀ = 1/(128L)` (`dsf0`) for the scalar operators, `δ₁` (`dsf1`) for the vector operators, and the
parameter of the localisation is `ε = 1/(4C_loc)` (`esf`). The conditions on `M` and `R` (`MCond`) involve only
`L`, `N` and these rates, so `M_sf` depends on `L` and `N` only (`M_choice`, through the congruences `thetaB_congr`,
`r1_congr`, ... and a reference sequence with the same `L`); the conditions on `α₁` (`AlphaConds`) are continuous in
`α₁` and strict at `α₁ = 0` (`alpha_choice`). `small_field_setting` gives all of them.

All the numbers depend on `L`, `N`, `G` only: the constants of `scalarHyp_Wf` and of the torus theorems are
uniform in the sequences with a given `h = (L - 1)/2`, and `a` is chosen at a reference sequence with the block size
`L` and transferred by `AlphaConds_congr`.

* `hn_of_mM`, `CD_zero`, `CTd_zero`, `CPd_zero`, `KDL_zero`, `Kcomp_zero`, `thetaB_pos'`, `Cloc_pos`;
* `dsf0`, `dsf1`, `esf`, `Econj_zero_le`, `Econj_zero_le'`;
* `etaW`, `AlphaConds`, `alpha_choice`;
* `r1_congr`, `c1_congr`, `thetaB_congr`, `kap0_congr`, `CPk_congr`, `CIone_congr`, `CPvU_congr`, `ThK`,
  `ThetaIMS_eq`, `MCond`, `M_choice`;
* `AlphaConds_congr`, `small_field_setting`, `esf_le_one`.
-/
module

public import CoreLean.SFAnalyticGs

@[expose] public section

open Finset Matrix
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace SFBounds

open Lattices SeqDom Blocks SmallFieldBlocks SFBox SFBox.SeqDomBox SmallFieldDecay SmallFieldCoercivity SFLocal
  SequenceOperators CompressedInverse ConcretePairing PartitionUnity RegularAverages AxialStraightLattice BoxGeometry

/-! ### The size of the torus -/

/-- **`M ≥ L²` gives the size condition of the torus**: `4h + 4 ≤ 2(2h + 1)^{m_T + (k - l)}` for every `l`, since
`m_M ≤ m_T`. -/
lemma hn_of_mM (S : SeqDom) (h2 : 2 ≤ S.mM) :
    ∀ l, 4 * SequenceAverages.hS S + 4 ≤ MultiscaleAverages.nn (SequenceAverages.hS S) S.mT S.k l := by
  intro l
  have hT : 2 ≤ S.mT := h2.trans S.mM_le
  have h1 : 1 ≤ SequenceAverages.hS S := one_le_hS S S.three_le_L
  unfold MultiscaleAverages.nn
  have hp : (2 * SequenceAverages.hS S + 1) ^ 2 ≤ (2 * SequenceAverages.hS S + 1) ^ (S.mT + (S.k - l)) :=
    Nat.pow_le_pow_right (by omega) (by omega)
  nlinarith

/-! ### The numbers at the trivial field -/

lemma CD_zero (S : SeqDom) (N : ℕ) (δ : ℝ) : CD S N δ 0 0 = 0 := by simp [CD]

lemma CTd_zero (S : SeqDom) (N : ℕ) (δ : ℝ) : CTd S N δ 0 0 = 0 := by simp [CTd, CD_zero]

lemma CPd_zero (S : SeqDom) (N : ℕ) (δ : ℝ) : ScalarHyp.CPd S N δ 0 0 = 0 := by
  simp [ScalarHyp.CPd, ScalarHyp.CPdA, ScalarHyp.CPdB1, ScalarHyp.CPdB2, ScalarHyp.CPdB3, ScalarHyp.CPdB4,
    CD_zero, CTd_zero]

lemma KDL_zero (S : SeqDom) (N : ℕ) (δ : ℝ) : KDL S N δ 0 0 = 0 := by simp [KDL, CPd_zero]

lemma Kcomp_zero (S : SeqDom) (N : ℕ) (δ : ℝ) : Kcomp S N δ 0 0 = 0 := by simp [Kcomp, KDL_zero]

lemma c1_nonneg' (S : SeqDom) (t : ℝ) : 0 ≤ (S.toContSeq).c1 (1 / 2) t := by
  unfold Summation.ContSeq.c1; positivity

lemma thetaB_pos' (S : SeqDom) (N : ℕ) [NeZero N] {δ : ℝ} (hδ : 0 < δ) : 0 < thetaB S N δ := by
  have hκ : 0 ≤ kappaB S N δ := by
    have := c1_nonneg' S (3 / 4 * δ)
    unfold kappaB CG2 Cv C2 CTh CF Ksf Csc; positivity
  have := c1_nonneg' S (1 / 8 * δ)
  unfold thetaB gammaB
  exact lt_min (by positivity) (lt_min (by positivity) (by positivity))

lemma Cloc_pos (L : ℕ) : 0 < Cloc L := by unfold Cloc SFOneLayer.Col; positivity

/-! ### The choices of `δ₀`, `δ₁`, `ε` -/

/-- The rate `δ₀ = 1/(128L)` of the scalar operators. -/
def dsf0 (S : SeqDom) : ℝ := 1 / (128 * S.L)

/-- The threshold `(2^{13}C_loc)^{-1}` of the conjugated estimate. -/
def Tsf (S : SeqDom) : ℝ := (2 ^ 13 * Cloc S.L)⁻¹

/-- The coefficient of `δ₁` in `E_conj` at the trivial field. -/
def Ksf1 (S : SeqDom) (N : ℕ) : ℝ := 16 * (S.L : ℝ) ^ 2 + 4 * |CPvU S N (dsf0 S) 0| + 96 * (S.L : ℝ) ^ 3 + 1

/-- The rate `δ₁` of the vector operators. -/
def dsf1 (S : SeqDom) (N : ℕ) : ℝ :=
  min (1 / (128 * S.L)) (min (1 / 4 * (7 / 32 * thetaB S N (dsf0 S))) (Tsf S / (4 * Ksf1 S N)))

/-- The parameter `ε = 1/(4C_loc)` of the localisation. -/
def esf (S : SeqDom) : ℝ := 1 / (4 * Cloc S.L)

lemma dsf0_pos (S : SeqDom) : 0 < dsf0 S := by have := CoreLean.SFBox.SeqDomBox.L_pos' S; unfold dsf0; positivity

lemma Tsf_pos (S : SeqDom) : 0 < Tsf S := by have := Cloc_pos S.L; unfold Tsf; positivity

lemma Ksf1_pos (S : SeqDom) (N : ℕ) : 0 < Ksf1 S N := by have := CoreLean.SFBox.SeqDomBox.L_pos' S; unfold Ksf1; positivity

lemma dsf1_pos (S : SeqDom) (N : ℕ) [NeZero N] : 0 < dsf1 S N := by
  have := CoreLean.SFBox.SeqDomBox.L_pos' S
  have := thetaB_pos' S N (dsf0_pos S)
  have := Tsf_pos S
  have := Ksf1_pos S N
  unfold dsf1
  exact lt_min (by positivity) (lt_min (by positivity) (by positivity))

lemma dsf1_le_one (S : SeqDom) (N : ℕ) : dsf1 S N ≤ 1 := by
  have hL : (1 : ℝ) ≤ S.L := by have := S.three_le_L; exact_mod_cast (by omega : 1 ≤ S.L)
  refine (min_le_left _ _).trans ?_
  rw [div_le_one (by positivity)]; linarith

lemma esf_pos (S : SeqDom) : 0 < esf S := by have := Cloc_pos S.L; unfold esf; positivity

/-- **`E_conj` at the trivial field with the rate `δ₁`** is at most `T/4`. -/
lemma Econj_zero_le (S : SeqDom) (N : ℕ) [NeZero N] (C Ko : ℝ) :
    Econj S N (dsf0 S) 0 0 (dsf1 S N) (epsQ S N C Ko 0 (dsf1 S N)) ≤ Tsf S / 4 := by
  have hd := dsf1_pos S N
  have hd1 := dsf1_le_one S N
  have hK := Ksf1_pos S N
  have hdT : dsf1 S N ≤ Tsf S / (4 * Ksf1 S N) := (min_le_right _ _).trans (min_le_right _ _)
  have hdK : dsf1 S N * Ksf1 S N ≤ Tsf S / 4 := by
    rw [le_div_iff₀ (by positivity)] at hdT; linarith
  have hL := CoreLean.SFBox.SeqDomBox.L_pos' S
  have hsq : dsf1 S N ^ 2 ≤ dsf1 S N := by nlinarith
  have hab := le_abs_self (CPvU S N (dsf0 S) 0)
  simp only [Econj, epsQ, Kcomp_zero, mul_zero, zero_mul, Real.exp_zero, sub_self, add_zero, zero_add]
  unfold Ksf1 at hdK
  nlinarith [mul_nonneg (by positivity : (0 : ℝ) ≤ 16 * (S.L : ℝ) ^ 2) (sub_nonneg.2 hsq)]

/-- **`E_conj` at the trivial field with the rate `0`** is at most `T/4`. -/
lemma Econj_zero_le' (S : SeqDom) (N : ℕ) [NeZero N] (C Ko : ℝ) :
    Econj S N (dsf0 S) 0 0 0 (epsQ S N C Ko 0 (dsf1 S N)) ≤ Tsf S / 4 := by
  have hd := dsf1_pos S N
  have hK := Ksf1_pos S N
  have hdT : dsf1 S N ≤ Tsf S / (4 * Ksf1 S N) := (min_le_right _ _).trans (min_le_right _ _)
  have hdK : dsf1 S N * Ksf1 S N ≤ Tsf S / 4 := by
    rw [le_div_iff₀ (by positivity)] at hdT; linarith
  have hL := CoreLean.SFBox.SeqDomBox.L_pos' S
  have hab := abs_nonneg (CPvU S N (dsf0 S) 0)
  simp only [Econj, epsQ, Kcomp_zero, mul_zero, zero_mul, Real.exp_zero, sub_self, add_zero, zero_add]
  unfold Ksf1 at hdK
  nlinarith

/-! ### The choice of `α₁` -/

/-- The size `η = √N(e^{C'K_oα₁L/2} - 1)` of the transports `W_𝐔` (`scalarHyp_Wf`). -/
def etaW (S : SeqDom) (N : ℕ) (Ko C' α₁ : ℝ) : ℝ := Real.sqrt N * (Real.exp (C' * (Ko * (α₁ * S.L)) / 2) - 1)

lemma etaW_zero (S : SeqDom) (N : ℕ) (Ko C' : ℝ) : etaW S N Ko C' 0 = 0 := by simp [etaW]

lemma etaW_cont (S : SeqDom) (N : ℕ) (Ko C' : ℝ) : Continuous (etaW S N Ko C') := by
  unfold etaW; fun_prop

lemma CD_cont (S : SeqDom) (N : ℕ) (δ : ℝ) {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g) :
    Continuous fun t => CD S N δ (f t) (g t) := by
  unfold CD Cg; fun_prop

lemma CTd_cont (S : SeqDom) (N : ℕ) (δ : ℝ) {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g) :
    Continuous fun t => CTd S N δ (f t) (g t) := by
  have := CD_cont S N δ hf hg
  unfold CTd; fun_prop

lemma CPdA_cont (S : SeqDom) (N : ℕ) (δ : ℝ) {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g) :
    Continuous fun t => ScalarHyp.CPdA S N δ (f t) (g t) := by
  have := CD_cont S N δ hf hg
  unfold ScalarHyp.CPdA; fun_prop

lemma CPdB1_cont (S : SeqDom) (N : ℕ) (δ : ℝ) {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g) :
    Continuous fun t => ScalarHyp.CPdB1 S N δ (f t) (g t) := by
  have := CD_cont S N δ hf hg
  unfold ScalarHyp.CPdB1; fun_prop

lemma CPdB2_cont (S : SeqDom) (N : ℕ) (δ : ℝ) {g : ℝ → ℝ} (hg : Continuous g) :
    Continuous fun t => ScalarHyp.CPdB2 S N δ (g t) := by
  unfold ScalarHyp.CPdB2; fun_prop

lemma CPdB3_cont (S : SeqDom) (N : ℕ) (δ : ℝ) {g : ℝ → ℝ} (hg : Continuous g) :
    Continuous fun t => ScalarHyp.CPdB3 S N δ (g t) := by
  unfold ScalarHyp.CPdB3; fun_prop

lemma CPdB4_cont (S : SeqDom) (N : ℕ) (δ : ℝ) {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g) :
    Continuous fun t => ScalarHyp.CPdB4 S N δ (f t) (g t) := by
  have := CTd_cont S N δ hf hg
  unfold ScalarHyp.CPdB4; fun_prop

lemma CPd_cont (S : SeqDom) (N : ℕ) (δ : ℝ) {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g) :
    Continuous fun t => ScalarHyp.CPd S N δ (f t) (g t) :=
  ((((CPdA_cont S N δ hf hg).add (CPdB1_cont S N δ hf hg)).add (CPdB2_cont S N δ hg)).add
    (CPdB3_cont S N δ hg)).add (CPdB4_cont S N δ hf hg)

lemma Kcomp_cont (S : SeqDom) (N : ℕ) (δ : ℝ) {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g) :
    Continuous fun t => Kcomp S N δ (f t) (g t) := by
  have := CPd_cont S N δ hf hg
  unfold Kcomp KDL; fun_prop

lemma CPvU_cont (S : SeqDom) (N : ℕ) (δ : ℝ) {f : ℝ → ℝ} (hf : Continuous f) :
    Continuous fun t => CPvU S N δ (f t) := by
  unfold CPvU ScalarHyp.CPg Cg; fun_prop

lemma Econj_cont (S : SeqDom) (N : ℕ) (δ0 δ : ℝ) {f g e : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g)
    (he : Continuous e) : Continuous fun t => Econj S N δ0 (f t) (g t) δ (e t) := by
  have := Kcomp_cont S N δ0 hf hg
  have := CPvU_cont S N δ0 hf
  unfold Econj; fun_prop

lemma epsQ_cont (S : SeqDom) (N : ℕ) (C Ko δ : ℝ) : Continuous fun t => epsQ S N C Ko t δ := by
  unfold epsQ; fun_prop

/-- The constant `cDec` of `eq:sf-vector-decay` is continuous in the size `α₁` of the field, at the window
width `etaW` and the coupling `epsQ` of that size. -/
lemma cDec_continuous (S : SeqDom) (N : ℕ) (δ0 δ Ko C' C Ko' : ℝ) :
    Continuous fun t => cDec S N δ0 t (etaW S N Ko C' t) C Ko' δ :=
  continuous_const.sub (Econj_cont S N δ0 δ continuous_id (etaW_cont S N Ko C') (epsQ_cont S N C Ko' δ))

/-- **The smallness conditions on `α₁`** for the constants `c, K_o, C, K'_o, C'` of a torus theorem and
`c_W, K_W, C_W, C'_W` of `scalarHyp_Wf`, at the rates `δ₀`, `δ₁`, with `η = η_W(α₁)`. -/
def AlphaConds (S : SeqDom) (N : ℕ) (c Ko C Ko' C' cW KoW CW CW' α₁ : ℝ) : Prop :=
  α₁ * S.L < c ∧ Ko * (α₁ * S.L) ≤ c ∧ Ko' * (α₁ * S.L) ≤ c ∧
  Real.exp (4 * (S.L : ℝ) ^ 3 * C' * (Ko' * (α₁ * S.L))) - 1 ≤ 1 ∧
  α₁ ≤ 1 / 512 ∧ 480 * (S.L : ℝ) ^ 4 * α₁ ≤ 1 ∧ 324 * CZ N * (S.L : ℝ) ^ 6 * α₁ ≤ 1 ∧
  CTd S N (dsf0 S) α₁ (etaW S N KoW CW' α₁) * (S.toContSeq).c1 (1 / 2) (1 / 32 * dsf0 S) ≤ gammaB N / 4 ∧
  0 < cDec S N (dsf0 S) α₁ (etaW S N KoW CW' α₁) C Ko (dsf1 S N) ∧
  0 < (2 ^ 13 * Cloc S.L)⁻¹ - Econj S N (dsf0 S) α₁ (etaW S N KoW CW' α₁) 0 (epsQ S N C Ko α₁ (dsf1 S N)) ∧
  α₁ * S.L ≤ cW ∧ KoW * (α₁ * S.L) ≤ cW ∧ 2 * CW * (KoW * (α₁ * S.L)) ≤ Real.log 2 ∧
  64 * (S.L : ℝ) ^ 2 * α₁ ≤ 1 ∧
  (4 * (6 * α₁) + (6 * α₁) ^ 2) * (6 * (S.L : ℝ) ^ 2) + 6 * Real.sqrt N * etaW S N KoW CW' α₁ ≤ 1 / 8

/-- **The choice of `α₁`**: for given constants with `c, c_W > 0` there is `a > 0` such that the conditions hold for
`0 ≤ α₁ ≤ a` (each condition is continuous in `α₁` and strict at `α₁ = 0`: `η_W(0) = 0`, `C_{Td}(δ, 0, 0) = 0`,
`K_comp(δ, 0, 0) = 0`, and `E_conj ≤ T/4` there by `Econj_zero_le`, `Econj_zero_le'`). -/
theorem alpha_choice (S : SeqDom) (N : ℕ) [NeZero N] (c Ko C Ko' C' cW KoW CW CW' : ℝ) (hc : 0 < c) (hcW : 0 < cW) :
    ∃ a : ℝ, 0 < a ∧ ∀ α₁, 0 ≤ α₁ → α₁ ≤ a → AlphaConds S N c Ko C Ko' C' cW KoW CW CW' α₁ := by
  have hT := Tsf_pos S
  have hη := etaW_cont S N KoW CW'
  have hγ : 0 < gammaB N := by unfold gammaB; positivity
  have hcl : Continuous (fun t : ℝ => t) := continuous_id
  -- each condition holds near `0`
  have e1 : ∀ᶠ t in nhds (0 : ℝ), t * S.L < c :=
    (by fun_prop : Continuous fun t : ℝ => t * S.L).continuousAt.eventually_lt continuousAt_const (by simpa using hc)
  have lin : ∀ (K b : ℝ), 0 < b → ∀ᶠ t in nhds (0 : ℝ), K * t ≤ b := fun K b hb =>
    ((by fun_prop : Continuous fun t : ℝ => K * t).continuousAt.eventually_lt continuousAt_const
      (by simpa using hb)).mono fun _ h => h.le
  have e2 : ∀ᶠ t in nhds (0 : ℝ), Ko * (t * S.L) ≤ c := (lin (Ko * S.L) c hc).mono fun t h => by linarith [show Ko * (t * S.L) = Ko * S.L * t by ring]
  have e3 : ∀ᶠ t in nhds (0 : ℝ), Ko' * (t * S.L) ≤ c := (lin (Ko' * S.L) c hc).mono fun t h => by linarith [show Ko' * (t * S.L) = Ko' * S.L * t by ring]
  have e4 : ∀ᶠ t in nhds (0 : ℝ), Real.exp (4 * (S.L : ℝ) ^ 3 * C' * (Ko' * (t * S.L))) - 1 ≤ 1 := by
    have hc4 : Continuous fun t : ℝ => Real.exp (4 * (S.L : ℝ) ^ 3 * C' * (Ko' * (t * S.L))) - 1 := by fun_prop
    refine (ContinuousAt.eventually_lt (g := fun _ => (1 : ℝ)) hc4.continuousAt continuousAt_const ?_).mono
      fun _ h => h.le
    simp
  have e5 : ∀ᶠ t in nhds (0 : ℝ), t ≤ 1 / 512 := (lin 1 (1 / 512) (by norm_num)).mono fun t h => by linarith
  have e6 := lin (480 * (S.L : ℝ) ^ 4) 1 one_pos
  have e7 := lin (324 * CZ N * (S.L : ℝ) ^ 6) 1 one_pos
  have e8 : ∀ᶠ t in nhds (0 : ℝ),
      CTd S N (dsf0 S) t (etaW S N KoW CW' t) * (S.toContSeq).c1 (1 / 2) (1 / 32 * dsf0 S) ≤ gammaB N / 4 :=
    (ContinuousAt.eventually_lt (g := fun _ => gammaB N / 4)
      ((CTd_cont S N (dsf0 S) hcl hη).mul continuous_const).continuousAt continuousAt_const
      (by simp only [Pi.mul_apply]; rw [etaW_zero, CTd_zero, zero_mul]; positivity)).mono fun _ h => h.le
  have e9 : ∀ᶠ t in nhds (0 : ℝ), 0 < cDec S N (dsf0 S) t (etaW S N KoW CW' t) C Ko (dsf1 S N) := by
    have hcont : Continuous fun t => Econj S N (dsf0 S) t (etaW S N KoW CW' t) (dsf1 S N)
        (epsQ S N C Ko t (dsf1 S N)) := Econj_cont S N _ _ hcl hη (epsQ_cont S N C Ko _)
    have h0 : Econj S N (dsf0 S) 0 (etaW S N KoW CW' 0) (dsf1 S N) (epsQ S N C Ko 0 (dsf1 S N)) ≤ Tsf S / 4 := by
      rw [etaW_zero]; exact Econj_zero_le S N C Ko
    refine (ContinuousAt.eventually_lt (g := fun _ => Tsf S) hcont.continuousAt continuousAt_const
      (by show _ < Tsf S; linarith)).mono fun t h => ?_
    unfold cDec; unfold Tsf at h; linarith
  have e10 : ∀ᶠ t in nhds (0 : ℝ), 0 < (2 ^ 13 * Cloc S.L)⁻¹ -
      Econj S N (dsf0 S) t (etaW S N KoW CW' t) 0 (epsQ S N C Ko t (dsf1 S N)) := by
    have hcont : Continuous fun t => Econj S N (dsf0 S) t (etaW S N KoW CW' t) 0
        (epsQ S N C Ko t (dsf1 S N)) := Econj_cont S N _ _ hcl hη (epsQ_cont S N C Ko _)
    have h0 : Econj S N (dsf0 S) 0 (etaW S N KoW CW' 0) 0 (epsQ S N C Ko 0 (dsf1 S N)) ≤ Tsf S / 4 := by
      rw [etaW_zero]; exact Econj_zero_le' S N C Ko
    refine (ContinuousAt.eventually_lt (g := fun _ => Tsf S) hcont.continuousAt continuousAt_const
      (by show _ < Tsf S; linarith)).mono fun t h => ?_
    unfold Tsf at h; linarith
  have e11 : ∀ᶠ t in nhds (0 : ℝ), t * S.L ≤ cW := (lin S.L cW hcW).mono fun t h => by linarith [show t * S.L = S.L * t by ring]
  have e12 : ∀ᶠ t in nhds (0 : ℝ), KoW * (t * S.L) ≤ cW := (lin (KoW * S.L) cW hcW).mono fun t h => by linarith [show KoW * (t * S.L) = KoW * S.L * t by ring]
  have e13 : ∀ᶠ t in nhds (0 : ℝ), 2 * CW * (KoW * (t * S.L)) ≤ Real.log 2 :=
    (lin (2 * CW * KoW * S.L) (Real.log 2) (Real.log_pos one_lt_two)).mono fun t h => by
    linarith [show 2 * CW * (KoW * (t * S.L)) = 2 * CW * KoW * S.L * t by ring]
  have e14 := lin (64 * (S.L : ℝ) ^ 2) 1 one_pos
  have e15 : ∀ᶠ t in nhds (0 : ℝ),
      (4 * (6 * t) + (6 * t) ^ 2) * (6 * (S.L : ℝ) ^ 2) + 6 * Real.sqrt N * etaW S N KoW CW' t ≤ 1 / 8 :=
    (ContinuousAt.eventually_lt (g := fun _ => (1 / 8 : ℝ))
      ((by fun_prop : Continuous fun t : ℝ => (4 * (6 * t) + (6 * t) ^ 2) * (6 * (S.L : ℝ) ^ 2)).add
      (continuous_const.mul hη)).continuousAt continuousAt_const
      (by simp only [Pi.add_apply, Pi.mul_apply]; rw [etaW_zero]; norm_num)).mono fun _ h => h.le
  have hall := e1.and (e2.and (e3.and (e4.and (e5.and (e6.and (e7.and (e8.and (e9.and (e10.and (e11.and
    (e12.and (e13.and (e14.and e15)))))))))))))
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff.1 hall
  refine ⟨r / 2, by positivity, fun α₁ hα0 hαa => ?_⟩
  have hd : dist α₁ 0 < r := by
    rw [Real.dist_eq, sub_zero, abs_of_nonneg hα0]; linarith
  exact hball hd

/-! ### The choice of `M` and `R` -/

lemma r1_congr {S S' : SeqDom} (h : S.L = S'.L) (α δ : ℝ) : (S.toContSeq).r1 α δ = (S'.toContSeq).r1 α δ := by
  unfold Summation.ContSeq.r1; simp only [toContSeq, h]

lemma c1_congr {S S' : SeqDom} (h : S.L = S'.L) (α δ : ℝ) : (S.toContSeq).c1 α δ = (S'.toContSeq).c1 α δ := by
  unfold Summation.ContSeq.c1; simp only [toContSeq, h]

lemma thetaB_congr {S S' : SeqDom} (h : S.L = S'.L) (N : ℕ) (δ : ℝ) : thetaB S N δ = thetaB S' N δ := by
  unfold thetaB kappaB CG2 Cv C2 CTh CF Ksf Csc
  simp only [c1_congr h, h]

lemma kap0_congr {S S' : SeqDom} (h : S.L = S'.L) (N : ℕ) (δ : ℝ) : kap0 S N δ = kap0 S' N δ := by
  unfold kap0; rw [thetaB_congr h, h]

lemma CPk_congr {S S' : SeqDom} (h : S.L = S'.L) (N : ℕ) (δ : ℝ) : CPk S N δ = CPk S' N δ := by
  unfold CPk Cv C2 CTh CF Ksf Csc
  simp only [c1_congr h, thetaB_congr h, h]

lemma CIone_congr {S S' : SeqDom} (h : S.L = S'.L) (N : ℕ) (δ κ : ℝ) : CIone S N δ κ = CIone S' N δ κ := by
  unfold CIone
  simp only [CPk_congr h, c1_congr h, thetaB_congr h, h]

lemma CPvU_congr {S S' : SeqDom} (h : S.L = S'.L) (N : ℕ) (δ α₁ : ℝ) : CPvU S N δ α₁ = CPvU S' N δ α₁ := by
  unfold CPvU ScalarHyp.CPg Cg Cd Cv C2 CTh CF Ksf Ksfb Csc
  simp only [c1_congr h, thetaB_congr h, h]

lemma dsf0_congr {S S' : SeqDom} (h : S.L = S'.L) : dsf0 S = dsf0 S' := by unfold dsf0; rw [h]

lemma dsf1_congr {S S' : SeqDom} (h : S.L = S'.L) (N : ℕ) : dsf1 S N = dsf1 S' N := by
  unfold dsf1 Tsf Ksf1
  rw [dsf0_congr h, thetaB_congr h, CPvU_congr h, h]

lemma esf_congr {S S' : SeqDom} (h : S.L = S'.L) : esf S = esf S' := by unfold esf; rw [h]

/-- The coefficient of `(L^{m_M})^{-2}` in `Θ_IMS`. -/
def ThK (S : SeqDom) (N : ℕ) (δ Cl ε : ℝ) : ℝ :=
  (Cl + 1) * (384 * Cpu S.L ^ 2 * (S.L : ℝ) ^ 6 + 1 / 2 * (3 * (S.L : ℝ) ^ 2 * (1536 * Cpu S.L ^ 2 * (S.L : ℝ) ^ 4)))
    * 2 ^ 12 +
  Cl / 2 * (KP S.L * (CPk S N δ * (16 / (7 / 32 * thetaB S N δ) ^ 2 + 32) *
    (((S.toContSeq).c1 (1 / 2) (7 / 32 * thetaB S N δ) +
      (S.L : ℝ) ^ 4 * (S.toContSeq).c1 (1 / 2) (7 / 32 * thetaB S N δ / 2)) / 2))) +
  Cl * ε⁻¹ * (384 * Cpu S.L ^ 2 * (S.L : ℝ) ^ 4) * 2 ^ 12

lemma ThetaIMS_eq (S : SeqDom) (N : ℕ) (δ Cl ε : ℝ) :
    ThetaIMS S N δ Cl ε = Cl * ε + (((S.L : ℝ) ^ S.mM) ^ 2)⁻¹ * ThK S N δ Cl ε := by
  unfold ThetaIMS CerrP KQ ThK; ring

lemma ThK_congr {S S' : SeqDom} (h : S.L = S'.L) (N : ℕ) (δ Cl ε : ℝ) : ThK S N δ Cl ε = ThK S' N δ Cl ε := by
  unfold ThK
  simp only [CPk_congr h, c1_congr h, thetaB_congr h, h]

/-- **The conditions on `M` and `R`** of the torus theorems, at the rates `δ₀ = dsf0`, `δ₁ = dsf1` and `ε = esf`. -/
structure MCond (S : SeqDom) (N : ℕ) : Prop where
  hRM2' : 2 * (S.L : ℝ) ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ)
  hRM18 : 18 * (S.L : ℝ) ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ)
  hRM11 : 11 * (S.L : ℝ) ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ)
  hRM8 : 8 * (S.L : ℝ) ^ 2 ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ)
  hR1' : 1 ≤ S.R * S.L ^ S.mM
  hn : ∀ l, 4 * SequenceAverages.hS S + 4 ≤ MultiscaleAverages.nn (SequenceAverages.hS S) S.mT S.k l
  hM : 12 ≤ S.L ^ S.mM
  hR : 12 * S.L ≤ S.R
  hRMb : (S.toContSeq).r1 (1 / 2) (1 / 32 * dsf0 S) ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ)
  hRMs4 : 32 * Real.log S.L / (1 / 4 * dsf0 S) ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ)
  hRMs0 : 32 * Real.log S.L / dsf0 S ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ)
  hRM10 : (S.toContSeq).r1 (1 / 2) (dsf0 S) ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ)
  hRMθs : 32 * Real.log S.L / (thetaB S N (dsf0 S) / 2) ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ)
  hRMθc : (S.toContSeq).r1 (1 / 2) (7 / 16 * thetaB S N (dsf0 S)) ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ)
  hRMc : (S.toContSeq).r1 (1 / 2) (3 / 4 * dsf0 S) ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ)
  hRMa : (S.toContSeq).r1 (1 / 2) (1 / 8 * dsf0 S) ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ)
  hRMq : (S.toContSeq).r1 (1 / 2) (thetaB S N (dsf0 S)) ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ)
  hRMq2 : (S.toContSeq).r1 (1 / 2) (thetaB S N (dsf0 S) / 2) ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ)
  hRMs8 : 32 * Real.log S.L / (thetaB S N (dsf0 S) / 4 / 2) ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ)
  hRMc8 : (S.toContSeq).r1 (1 / 2) (7 / 16 * (thetaB S N (dsf0 S) / 4)) ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ)
  hRMd2 : (S.toContSeq).r1 (1 / 2) (7 / 16 * (thetaB S N (dsf0 S) / 4) / 2) ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ)
  hRMds : 32 * Real.log S.L / (2 * (7 / 16 * (thetaB S N (dsf0 S) / 4))) ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ)
  hRMp2 : (S.toContSeq).r1 (1 / 2) (7 / 16 * thetaB S N (dsf0 S) / 2) ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ)
  hRMps : 32 * Real.log S.L / (2 * (7 / 16 * thetaB S N (dsf0 S))) ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ)
  hRMsum : (S.toContSeq).r1 (1 / 2) (7 / 32 * thetaB S N (dsf0 S)) ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ)
  hRMsum2 : (S.toContSeq).r1 (1 / 2) (7 / 32 * thetaB S N (dsf0 S) / 2) ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ)
  hRMss : 32 * Real.log S.L / (2 * (7 / 32 * thetaB S N (dsf0 S))) ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ)
  hR1 : 1 ≤ S.R
  hRMn : 2 * S.L ≤ S.R * S.L ^ S.mM
  hcutS : 8 * Real.exp (-(2 * (kap0 S N (dsf0 S) * (((S.L ^ S.mM : ℕ) : ℝ) / S.L)))) *
    Kbar S.L (kap0 S N (dsf0 S)) (CIone S N (dsf0 S) (kap0 S N (dsf0 S))) Cbump ≤ 1 / 16
  hΘ : ThetaIMS S N (dsf0 S) (Cloc S.L) (esf S) ≤ 1 / 2
  hRMs₁ : 32 * Real.log S.L / dsf1 S N ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ)
  hRM1₁ : (S.toContSeq).r1 (1 / 2) (dsf1 S N) ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ)
  hRMF : Real.log S.L / ((S.R * S.L ^ S.mM : ℕ) : ℝ) ≤ 7 / 64 * thetaB S N (dsf0 S)

lemma kap0_pos (S : SeqDom) (N : ℕ) [NeZero N] {δ : ℝ} (hδ : 0 < δ) : 0 < kap0 S N δ := by
  have := thetaB_pos' S N hδ
  have := CoreLean.SFBox.SeqDomBox.L_pos' S
  unfold kap0; exact lt_min (by positivity) (by positivity)

/-- **The choice of `M_sf` and `R_sf = 21L`**: there is `m₀ ≥ 2`, depending on `L` and `N` only, such that every
sequence with the block size `L`, `m_M ≥ m₀` and `R ≥ 21L` satisfies the conditions `MCond`. The thresholds are
those of a reference sequence with the same `L` (they depend on the sequence only through `L`: `thetaB_congr`,
`r1_congr`, ...), and the two conditions which depend on `M` itself tend to `0` and `1/4` as `m_M → ∞`. -/
theorem M_choice (L N : ℕ) [NeZero N] :
    ∃ m0 : ℕ, 2 ≤ m0 ∧ ∀ S : SeqDom, S.L = L → m0 ≤ S.mM → 21 * L ≤ S.R → MCond S N := by
  by_cases hex : ∃ S₀ : SeqDom, S₀.L = L
  swap
  · exact ⟨2, le_rfl, fun S hS => absurd ⟨S, hS⟩ hex⟩
  obtain ⟨S₀, hS₀⟩ := hex
  have hL1 : (1 : ℝ) < S₀.L := by have := S₀.three_le_L; exact_mod_cast (by omega : 1 < S₀.L)
  have hLp : (0 : ℝ) < S₀.L := by linarith
  have hlog : 0 < Real.log S₀.L := Real.log_pos hL1
  have hpow : Filter.Tendsto (fun m : ℕ => (S₀.L : ℝ) ^ m) Filter.atTop Filter.atTop :=
    tendsto_pow_atTop_atTop_of_one_lt hL1
  have ev : ∀ t : ℝ, ∀ᶠ m : ℕ in Filter.atTop, t ≤ (S₀.L : ℝ) ^ m := fun t => hpow.eventually_ge_atTop t
  set d0 := dsf0 S₀
  set θ := thetaB S₀ N d0
  set d1 := dsf1 S₀ N
  set r := fun t : ℝ => (S₀.toContSeq).r1 (1 / 2) t
  have hθ : 0 < θ := thetaB_pos' S₀ N (dsf0_pos S₀)
  -- the condition of the cut-off
  have hκ := kap0_pos S₀ N (dsf0_pos S₀)
  set Kb := Kbar S₀.L (kap0 S₀ N d0) (CIone S₀ N d0 (kap0 S₀ N d0)) Cbump
  have evcut : ∀ᶠ m : ℕ in Filter.atTop,
      8 * Real.exp (-(2 * (kap0 S₀ N d0 * ((S₀.L : ℝ) ^ m / S₀.L)))) * Kb < 1 / 16 := by
    have h1 : Filter.Tendsto (fun m : ℕ => 2 * (kap0 S₀ N d0 * ((S₀.L : ℝ) ^ m / S₀.L))) Filter.atTop
        Filter.atTop := by
      have : Filter.Tendsto (fun m : ℕ => (2 * kap0 S₀ N d0 / S₀.L) * (S₀.L : ℝ) ^ m) Filter.atTop
          Filter.atTop :=
        Filter.Tendsto.const_mul_atTop (by positivity : (0 : ℝ) < 2 * kap0 S₀ N d0 / S₀.L) hpow
      refine this.congr fun m => ?_
      have := hLp.ne'
      field_simp
    have h2 := (Real.tendsto_exp_neg_atTop_nhds_zero.comp h1).const_mul 8 |>.mul_const Kb
    simp only [mul_zero, zero_mul] at h2
    exact (Filter.Tendsto.eventually_lt_const (u := (1 / 16 : ℝ)) (by norm_num) h2).mono fun m h => by
      simpa [Function.comp] using h
  -- the condition of the localisation
  have hq : Filter.Tendsto (fun m : ℕ => (((S₀.L : ℝ) ^ m) ^ 2)⁻¹) Filter.atTop (nhds 0) := by
    refine (hpow.atTop_mul_atTop₀ hpow).inv_tendsto_atTop.congr fun m => ?_
    rw [Pi.inv_apply, sq]
  have evΘ : ∀ᶠ m : ℕ in Filter.atTop, (((S₀.L : ℝ) ^ m) ^ 2)⁻¹ * ThK S₀ N d0 (Cloc S₀.L) (esf S₀) < 1 / 4 := by
    have := hq.mul_const (ThK S₀ N d0 (Cloc S₀.L) (esf S₀))
    rw [zero_mul] at this
    exact this.eventually_lt_const (by norm_num)
  have hall := (ev (2 * S₀.L)).and ((ev (18 * S₀.L)).and ((ev (11 * S₀.L)).and ((ev (8 * (S₀.L : ℝ) ^ 2)).and
    ((ev 12).and ((ev (r (1 / 32 * d0))).and ((ev (32 * Real.log S₀.L / (1 / 4 * d0))).and
    ((ev (32 * Real.log S₀.L / d0)).and ((ev (r d0)).and ((ev (32 * Real.log S₀.L / (θ / 2))).and
    ((ev (r (7 / 16 * θ))).and ((ev (r (3 / 4 * d0))).and ((ev (r (1 / 8 * d0))).and ((ev (r θ)).and
    ((ev (r (θ / 2))).and ((ev (32 * Real.log S₀.L / (θ / 4 / 2))).and ((ev (r (7 / 16 * (θ / 4)))).and
    ((ev (r (7 / 16 * (θ / 4) / 2))).and ((ev (32 * Real.log S₀.L / (2 * (7 / 16 * (θ / 4))))).and
    ((ev (r (7 / 16 * θ / 2))).and ((ev (32 * Real.log S₀.L / (2 * (7 / 16 * θ)))).and
    ((ev (r (7 / 32 * θ))).and ((ev (r (7 / 32 * θ / 2))).and
    ((ev (32 * Real.log S₀.L / (2 * (7 / 32 * θ)))).and ((ev (32 * Real.log S₀.L / d1)).and
    ((ev (r d1)).and ((ev (64 * Real.log S₀.L / (7 * θ))).and (evcut.and evΘ)))))))))))))))))))))))))))
  obtain ⟨m1, hm1⟩ := Filter.eventually_atTop.1 hall
  refine ⟨max m1 2, le_max_right _ _, fun S hS hm hRR => ?_⟩
  have h : S.L = S₀.L := hS.trans hS₀.symm
  obtain ⟨t1, t2, t3, t4, t5, t6, t7, t8, t9, t10, t11, t12, t13, t14, t15, t16, t17, t18, t19, t20, t21, t22,
    t23, t24, t25, t26, t27, tcut, tΘ⟩ := hm1 S.mM (le_trans (le_max_left _ _) hm)
  have hm2 : 2 ≤ S.mM := le_trans (le_max_right _ _) hm
  have hR1 : 1 ≤ S.R := by have := S.three_le_L; omega
  have hRMS : (S₀.L : ℝ) ^ S.mM ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ) := by
    push_cast
    rw [h]
    have hR' : (1 : ℝ) ≤ S.R := by exact_mod_cast hR1
    have hp : (0 : ℝ) ≤ (S₀.L : ℝ) ^ S.mM := by positivity
    nlinarith only [hR', hp]
  have hRMSp : 0 < ((S.R * S.L ^ S.mM : ℕ) : ℝ) := lt_of_lt_of_le (by positivity) hRMS
  have hd0 := dsf0_congr h
  have hd1 := dsf1_congr h N
  have hθS : thetaB S N (dsf0 S) = θ := by rw [hd0, thetaB_congr h]
  have hrS : ∀ t, (S.toContSeq).r1 (1 / 2) t = r t := fun t => r1_congr h _ _
  have hLL : (S.L : ℝ) = S₀.L := by rw [h]
  refine
    { hRM2' := by rw [hLL]; linarith
      hRM18 := by rw [hLL]; linarith
      hRM11 := by rw [hLL]; linarith
      hRM8 := by rw [hLL]; linarith
      hR1' := by
        have : 0 < S.L ^ S.mM := pow_pos (by have := S.three_le_L; omega) _
        nlinarith only [this, hR1]
      hn := hn_of_mM S hm2
      hM := by
        have : (12 : ℝ) ≤ ((S.L ^ S.mM : ℕ) : ℝ) := by push_cast; rw [hLL]; exact t5
        exact_mod_cast this
      hR := by omega
      hRMb := by rw [hrS, hd0]; linarith
      hRMs4 := by rw [hd0, hLL]; linarith
      hRMs0 := by rw [hd0, hLL]; linarith
      hRM10 := by rw [hrS, hd0]; linarith
      hRMθs := by rw [hθS, hLL]; linarith
      hRMθc := by rw [hrS, hθS]; linarith
      hRMc := by rw [hrS, hd0]; linarith
      hRMa := by rw [hrS, hd0]; linarith
      hRMq := by rw [hrS, hθS]; linarith
      hRMq2 := by rw [hrS, hθS]; linarith
      hRMs8 := by rw [hθS, hLL]; linarith
      hRMc8 := by rw [hrS, hθS]; linarith
      hRMd2 := by rw [hrS, hθS]; linarith
      hRMds := by rw [hθS, hLL]; linarith
      hRMp2 := by rw [hrS, hθS]; linarith
      hRMps := by rw [hθS, hLL]; linarith
      hRMsum := by rw [hrS, hθS]; linarith
      hRMsum2 := by rw [hrS, hθS]; linarith
      hRMss := by rw [hθS, hLL]; linarith
      hR1 := hR1
      hRMn := by
        have : 1 ≤ S.L ^ S.mM := Nat.one_le_pow _ _ (by have := S.three_le_L; omega)
        nlinarith only [this, hRR, hR1, hS]
      hcutS := by
        rw [hd0, kap0_congr h, CIone_congr h, h]
        have e : (((S₀.L ^ S.mM : ℕ) : ℝ)) = (S₀.L : ℝ) ^ S.mM := by push_cast; rfl
        rw [e]; exact tcut.le
      hΘ := by
        rw [ThetaIMS_eq, hd0, esf_congr h, ThK_congr h, h]
        have hCl := Cloc_pos S₀.L
        have : Cloc S₀.L * esf S₀ = 1 / 4 := by unfold esf; field_simp
        rw [this]; linarith
      hRMs₁ := by rw [hd1, hLL]; linarith
      hRM1₁ := by rw [hrS, hd1]; linarith
      hRMF := by
        rw [hθS, hLL]
        have hT : 0 < 64 * Real.log S₀.L / (7 * θ) := by positivity
        have h1 : 64 * Real.log S₀.L / (7 * θ) ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ) := t27.trans hRMS
        rw [div_le_iff₀ hRMSp]
        rw [div_le_iff₀ (by positivity)] at h1
        nlinarith only [h1, hT, hlog, hθ] }

/-! ### The setting of the theorem -/

lemma AlphaConds_congr {S S' : SeqDom} (h : S.L = S'.L) (N : ℕ) (c Ko C Ko' C' cW KoW CW CW' α₁ : ℝ) :
    AlphaConds S N c Ko C Ko' C' cW KoW CW CW' α₁ ↔ AlphaConds S' N c Ko C Ko' C' cW KoW CW CW' α₁ := by
  have hd0 := dsf0_congr h
  have hd1 := dsf1_congr h N
  unfold AlphaConds etaW cDec Econj epsQ Kcomp KDL KPL ScalarHyp.CPd ScalarHyp.CPdA ScalarHyp.CPdB1
    ScalarHyp.CPdB2 ScalarHyp.CPdB3 ScalarHyp.CPdB4 CTd CD CPvU ScalarHyp.CPg CPk Cg Cd Cv C2 CTh CF Ksf Ksfb Csc
  simp only [hd0, hd1, c1_congr h, thetaB_congr h, h]

/-- **The hypotheses of the torus theorems from `M ≥ M_sf`, `R ≥ 21L`, `α₁ ≤ a`**: there is `m₀ ≥ 2` and there are the
constants of `scalarHyp_Wf`, depending on `L`, `N`, `G` only, such that for all constants `c > 0`, `K_o`, `C`, `K'_o`,
`C'` of a torus theorem there is `a > 0`, depending on these constants, `L`, `N`, `G` only, with the following
property: for every sequence with the block size `L`, `m_M ≥ m₀` and `R ≥ 21L` the conditions `MCond` hold, and every
regular field with `0 ≤ α₁ ≤ a` satisfies `ScalarHyp` at the transports `W_𝐔` with the rate `δ₀` and the conditions
`AlphaConds` (`M_choice`, `scalarHyp_Wf`, `alpha_choice` at a reference sequence with `AlphaConds_congr`). -/
theorem small_field_setting [NeZero N] (G : GaugeGroup N) (hGc : IsClosed G.mats) (hN : 1 ≤ N) (L : ℕ)
    (hL : 3 ≤ L) :
    ∃ m0 : ℕ, 2 ≤ m0 ∧ ∃ cW KoW CW CW' : ℝ, 0 < cW ∧ ∀ (c Ko C Ko' C' : ℝ), 0 < c → ∃ a : ℝ, 0 < a ∧
      ∀ S : SeqDom, S.L = L → m0 ≤ S.mM → 21 * L ≤ S.R →
        MCond S N ∧ ∀ (X : Fin 4 → Site (SequenceAverages.N0 S) → Matrix (Fin N) (Fin N) ℂ) (α₁ : ℝ),
          RegField S X α₁ → 0 ≤ α₁ → α₁ ≤ a →
          ScalarHyp S X α₁ (Wf S (cfgX X)) (etaW S N KoW CW' α₁) Set.univ (dsf0 S) ∧
            AlphaConds S N c Ko C Ko' C' cW KoW CW CW' α₁ := by
  obtain ⟨m0, hm0, hM⟩ := M_choice L N
  obtain ⟨cW, KoW, CW, CW', hcW, -, -, -, hSH⟩ := scalarHyp_Wf ((L - 1) / 2) (by omega) G hGc hN
  refine ⟨m0, hm0, cW, KoW, CW, CW', hcW, fun c Ko C Ko' C' hc => ?_⟩
  by_cases hex : ∃ S₀ : SeqDom, S₀.L = L
  swap
  · exact ⟨1, one_pos, fun S hS => absurd ⟨S, hS⟩ hex⟩
  obtain ⟨S₀, hS₀⟩ := hex
  obtain ⟨a, ha, hA⟩ := alpha_choice S₀ N c Ko C Ko' C' cW KoW CW CW' hc hcW
  refine ⟨a, ha, fun S hS hm hR => ?_⟩
  have hMC := hM S hS hm hR
  have hSh : SequenceAverages.hS S = (L - 1) / 2 := by unfold SequenceAverages.hS; rw [hS]
  refine ⟨hMC, fun X α₁ hX hα0 hαa => ?_⟩
  have hAC := (AlphaConds_congr (hS.trans hS₀.symm) N c Ko C Ko' C' cW KoW CW CW' α₁).2 (hA α₁ hα0 hαa)
  obtain ⟨-, -, -, -, -, -, -, -, -, -, hαW, hKW, hlogW, hα64, hsm⟩ := id hAC
  exact ⟨hSH S hSh hMC.hRM2' hMC.hn hX hα0 hαW hKW hlogW hα64 hsm hMC.hRM8 hMC.hRMs0 hMC.hRM10 (dsf0_pos S) le_rfl,
    hAC⟩

lemma esf_le_one (S : SeqDom) : esf S ≤ 1 := by
  have : (2 : ℝ) ≤ Cloc S.L := by
    unfold Cloc
    have : (0 : ℝ) ≤ SFOneLayer.Col * (1 + 2 ^ 17 * (S.L : ℝ) ^ 10) := by unfold SFOneLayer.Col; positivity
    linarith
  unfold esf; rw [div_le_one (by positivity)]; linarith

end SFBounds
end CoreLean

end
