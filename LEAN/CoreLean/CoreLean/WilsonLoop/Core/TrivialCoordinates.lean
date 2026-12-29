module

public import CoreLean.WilsonLoop.Core.FlatNumbers
public import CoreLean.WilsonLoop.Core.SecondOrder
public import CoreLean.WilsonLoop.Lattice.CurrentAnalytic
public import CoreLean.LAIVReal
public import CoreLean.DA4
public import CoreLean.CubeCovGc
public import CoreLean.JacZ

/-!
# Coordinates at the trivial pair

`def:trivial-coordinates` (Core, `BALABAN_CORE.tex`): the pair of a quintuple `P = (𝔄, 𝐁, K, ψ, p)` is
`(e^{ia₀𝔄}e^{ia₀𝐁}, p + ∂^*K + J(e^{ia₀𝔄}e^{ia₀𝐁}) - J(e^{ia₀𝐁}) + D_{e^{ia₀𝐁}}ψ)`, and `𝒩_Z(P)` is the largest of its
numbers in the units of the radii.

* `norm_sub_zero_le_of_adInvariant_seminorm`: `lem:second-order` for a seminorm.
* `Quint`, `Quint.cfg`, `Quint.second`: the quintuples and their pairs.
* `semB`, `sem1`, `sem0`, `sem2`, `semP`: the numbers as seminorms.
* `QCoord`, `QCoord.toQuint`, `semZ`: the space `𝓕_Z` and the seminorm `𝒩_Z`.
* `TrivTerm`: a function of the pairs which is holomorphic, bounded, and invariant at the pairs of the coordinates with
  `𝒩_Z < 1`; `TrivTerm.norm_sub_le`: its second order at the trivial pair.
-/

@[expose] public section

open Set
open scoped Matrix.Norms.L2Operator NNReal

noncomputable section

namespace CoreLean.WilsonLoop

open Lattices SeqDom SequenceAverages SequenceOperators RetainedSmallField RetainedVariational PairConcrete
  LatticePaths GaugeGroup CoreLean.WalkFamilies

/-! ### The second order for a seminorm -/

/-- **`lem:second-order` at `𝐀₀ = 0` for a seminorm** `𝒩`: the estimate for the norms `max(𝒩, δ‖·‖)` holds for every
`δ > 0`. -/
theorem norm_sub_zero_le_of_adInvariant_seminorm {N : ℕ} {G : GaugeGroup N} {hG : G.LieInput} {I : Type*} [Fintype I]
    (hsimple : G.IsSimple) (𝒩 : Seminorm ℂ (I → G.lieCSubmodule hG)) {ϱ : ℝ} {F : (I → G.lieCSubmodule hG) → ℂ}
    (hF : ∀ A, 𝒩 A < 1 → AnalyticAt ℂ F A) (hb : ∀ A, 𝒩 A < 1 → ‖F A‖ ≤ ϱ)
    (hinv : ∀ w : G.carrier, ∀ B : I → LieSpace hG, 𝒩 (realField hG I B) < 1 →
      𝒩 (realField hG I (adField hG I w B)) < 1 →
        F (realField hG I (adField hG I w B)) = F (realField hG I B))
    {H : I → G.lieCSubmodule hG} {σ : ℝ} (hσ : 0 < σ) (hσ4 : σ ≤ 1 / 4) (hH : 𝒩 H ≤ σ) :
    ‖F H - F 0‖ ≤ 8 * ϱ * σ ^ 2 := by
  have hϱ : 0 ≤ ϱ := (norm_nonneg _).trans (hb 0 (by rw [map_zero]; exact one_pos))
  have hH1 : 0 < ‖H‖ + 1 := by positivity
  set δ : ℝ≥0 := ⟨σ / (‖H‖ + 1), (div_pos hσ hH1).le⟩ with hδ
  have hδ0 : (0 : ℝ) < δ := div_pos hσ hH1
  set 𝒩' : Seminorm ℂ (I → G.lieCSubmodule hG) := 𝒩 ⊔ δ • normSeminorm ℂ _ with h𝒩'
  have e : ∀ A, 𝒩' A = max (𝒩 A) (δ * ‖A‖) := fun A => rfl
  have hle : ∀ A, 𝒩 A ≤ 𝒩' A := fun A => by rw [e]; exact le_max_left _ _
  have hH' : 𝒩' H ≤ σ := by
    rw [e]
    refine max_le hH ?_
    show σ / (‖H‖ + 1) * ‖H‖ ≤ σ
    rw [div_mul_eq_mul_div, div_le_iff₀ hH1]
    exact mul_le_mul_of_nonneg_left (by linarith only) hσ.le
  have h := norm_sub_zero_le_of_adInvariant hsimple (𝒩 := 𝒩') (fun A hA => by
      have h1 : δ * ‖A‖ ≤ 0 := by rw [← hA, e]; exact le_max_right _ _
      exact norm_le_zero_iff.1 (nonpos_of_mul_nonpos_right h1 hδ0)) one_pos
    (fun A hA => hF A ((hle A).trans_lt hA)) (fun A hA => hb A ((hle A).trans_lt hA))
    (fun w B h1 h2 => hinv w B ((hle _).trans_lt h1) ((hle _).trans_lt h2)) (H := H) (hH'.trans hσ4)
  rw [one_pow, div_one] at h
  exact h.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (apply_nonneg _ _) hH' 2) (by positivity))

/-! ### The quintuples -/

/-- **The quintuples** `P = (𝔄, 𝐁, K, ψ, p)`. -/
structure Quint (N n : ℕ) where
  A : Form1 N n
  B : Form1 N n
  K : Form2 N n
  ψ : Form0 N n
  p : Form1 N n

section Quint

variable {N n : ℕ} [NeZero n] {G : GaugeGroup N}
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

/-- The configuration `e^{ia𝐁}`. -/
def Quint.base (a : ℂ) (P : Quint N n) : Config N n := expMul a P.B 1

/-- **The configuration of the pair**, `e^{ia𝔄}e^{ia𝐁}`. -/
def Quint.cfg (a : ℂ) (P : Quint N n) : Config N n := expMul a P.A (P.base a)

/-- **The second entry of the pair**, `p + ∂^*K + J(e^{ia𝔄}e^{ia𝐁}) - J(e^{ia𝐁}) + D_{e^{ia𝐁}}ψ`. -/
def Quint.second (a : ℂ) (hG : G.LieInput) (P : Quint N n) : Form1 N n := fun μ x =>
  P.p μ x + Ds2 a 1 P.K μ x + current a hG (P.cfg a) μ x - current a hG (P.base a) μ x + D0 a (P.base a) P.ψ μ x

/-- The transform of a quintuple by a constant `w`. -/
def Quint.ad (w : GLN) (P : Quint N n) : Quint N n where
  A := AdF1 (fun _ => w) P.A
  B := AdF1 (fun _ => w) P.B
  K := AdF2 (fun _ => w) P.K
  ψ := AdF0 (fun _ => w) P.ψ
  p := AdF1 (fun _ => w) P.p

lemma one_gauge_const (w : GLN) : (1 : Config N n).gauge (fun _ => w) = 1 := by
  funext μ x
  show w * 1 * w⁻¹ = 1
  rw [mul_one, mul_inv_cancel]

theorem Quint.base_ad (a : ℂ) (w : GLN) (P : Quint N n) : (P.ad w).base a = (P.base a).gauge fun _ => w := by
  have h := DirectAction.expMul_gauge' a (1 : Config N n) P.B fun _ => w
  rw [one_gauge_const] at h
  exact h

theorem Quint.cfg_ad (a : ℂ) (w : GLN) (P : Quint N n) : (P.ad w).cfg a = (P.cfg a).gauge fun _ => w := by
  have h := DirectAction.expMul_gauge' a (P.base a) P.A fun _ => w
  rw [← Quint.base_ad] at h
  exact h

/-- **The pair of `Ad_wP` is the transform of the pair of `P`** for a constant `w` in `G` (`lem:trivial-coordinates`(ii)). -/
theorem Quint.second_ad (a : ℂ) (hG : G.LieInput) {w : GLN} (hw : w ∈ G.carrier) (P : Quint N n) :
    (P.ad w).second a hG = AdF1 (fun _ => w) (P.second a hG) := by
  have h1 : Ds2 a 1 (AdF2 (fun _ => w) P.K) = AdF1 (fun _ => w) (Ds2 a 1 P.K) := by
    have h := Ds2_gauge a (1 : Config N n) (fun _ => w) P.K
    rwa [one_gauge_const] at h
  have h2 : ∀ μ, Dfw a ((P.base a).gauge fun _ => w) μ (AdF0 (fun _ => w) P.ψ) =
      AdF0 (fun _ => w) (Dfw a (P.base a) μ P.ψ) := fun μ => Dfw_gauge a (P.base a) (fun _ => w) μ P.ψ
  funext μ x
  show Ad w (P.p μ x) + Ds2 a 1 (AdF2 (fun _ => w) P.K) μ x + current a hG ((P.ad w).cfg a) μ x -
    current a hG ((P.ad w).base a) μ x + Dfw a ((P.ad w).base a) μ (AdF0 (fun _ => w) P.ψ) x = Ad w (P.second a hG μ x)
  rw [Quint.cfg_ad, Quint.base_ad, current_gauge_of_mem_carrier a hG _ (fun _ => hw),
    current_gauge_of_mem_carrier a hG _ (fun _ => hw), h1, h2]
  show Ad w (P.p μ x) + Ad w (Ds2 a 1 P.K μ x) + Ad w (current a hG (P.cfg a) μ x) - Ad w (current a hG (P.base a) μ x) +
    Ad w (Dfw a (P.base a) μ P.ψ x) = _
  rw [← Ad_add, ← Ad_add, ← Ad_sub, ← Ad_add]
  rfl

end Quint

/-! ### The numbers as seminorms -/

section Seminorms

variable {N : ℕ} {E : Type*} [AddCommGroup E] [Module ℂ E]
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

/-- The largest of the numbers `w_t‖L_tP‖`. -/
def supSem {T : Type*} [Fintype T] (w : T → ℝ≥0) (L : T → E →ₗ[ℂ] Matrix (Fin N) (Fin N) ℂ) : Seminorm ℂ E :=
  Finset.univ.sup fun t => w t • (normSeminorm ℂ (Matrix (Fin N) (Fin N) ℂ)).comp (L t)

theorem supSem_le_iff {T : Type*} [Fintype T] {w : T → ℝ≥0} {L : T → E →ₗ[ℂ] Matrix (Fin N) (Fin N) ℂ} {P : E} {a : ℝ}
    (ha : 0 ≤ a) : supSem w L P ≤ a ↔ ∀ t, w t * ‖L t P‖ ≤ a :=
  ⟨fun h t => (Seminorm.le_finset_sup_apply (p := fun t => w t • (normSeminorm ℂ (Matrix (Fin N) (Fin N) ℂ)).comp (L t))
      (s := Finset.univ) (x := P) (Finset.mem_univ t)).trans h,
    fun h => Seminorm.finset_sup_apply_le ha fun t _ => h t⟩

end Seminorms

section Numbers

variable {N : ℕ} (S : SeqDom) (X : Set (Tor (ellT S.L S.mT))) (j : ℕ) (β : ℝ)
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "Fine" => Site (SequenceAverages.N0 S)

open Classical in
/-- A weight with a condition. -/
def condW (P : Prop) (w : ℝ) : ℝ≥0 := if P then w.toNNReal else 0

lemma condW_mul_le_iff {P : Prop} {w r a : ℝ} (hw : 0 ≤ w) (ha : 0 ≤ a) : condW P w * r ≤ a ↔ (P → w * r ≤ a) := by
  unfold condW
  split_ifs with h
  · rw [Real.coe_toNNReal _ hw]; exact ⟨fun h1 _ => h1, fun h1 => h1 h⟩
  · rw [NNReal.coe_zero, zero_mul]; exact ⟨fun _ h1 => absurd h1 h, fun _ => ha⟩

/-- The evaluation of a `1`-form. -/
def ev1 (ν : Fin 4) (x : Fine) : Form1 N (SequenceAverages.N0 S) →ₗ[ℂ] Mat where
  toFun A := A ν x
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- The first differences of a `1`-form. -/
def evD (μ ν : Fin 4) (x : Fine) : Form1 N (SequenceAverages.N0 S) →ₗ[ℂ] Mat :=
  (aC S)⁻¹ • (ev1 S ν (x + unit _ μ) - ev1 S ν x)

lemma evD_apply (μ ν : Fin 4) (x : Fine) (A : Form1 N (SequenceAverages.N0 S)) : evD S μ ν x A = dF S A μ ν x := rfl

/-- The evaluation of a `0`-form. -/
def ev0 (x : Fine) : Form0 N (SequenceAverages.N0 S) →ₗ[ℂ] Mat where
  toFun A := A x
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- The evaluation of a `2`-form. -/
def ev2 (μ ν : Fin 4) (x : Fine) : Form2 N (SequenceAverages.N0 S) →ₗ[ℂ] Mat where
  toFun A := A μ ν x
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- The weight of a pair of sites in a Hölder number. -/
def holW (x x' : Fine) : ℝ := sp S.L S.k j ^ 2 * ((Blocks.d1 x x' : ℝ) / (S.L : ℝ) ^ j) ^ (-β)

/-- **The number `ν₂`**: `a_j‖𝐁‖` and `a_j²‖∇𝐁‖`. -/
structure Lip1 (S : SeqDom) (X : Set (Tor (ellT S.L S.mT))) (j : ℕ) (h : ℝ) (B : Form1 N (SequenceAverages.N0 S)) :
    Prop where
  sup : ∀ ν, ∀ x ∈ bondsOf (fineSet S X) ν, sp S.L S.k j * ‖B ν x‖ ≤ h
  grad : ∀ μ ν x, PlaqIn (fineSet S X) μ ν x → sp S.L S.k j ^ 2 * ‖dF S B μ ν x‖ ≤ h

/-- The number `ν₂` as a seminorm. -/
def semB : Seminorm ℂ (Form1 N (SequenceAverages.N0 S)) :=
  supSem (T := Fin 4 × Fine) (fun t => condW (t.2 ∈ bondsOf (fineSet S X) t.1) (sp S.L S.k j)) (fun t => ev1 S t.1 t.2) ⊔
    supSem (T := Fin 4 × Fin 4 × Fine) (fun t => condW (PlaqIn (fineSet S X) t.1 t.2.1 t.2.2) (sp S.L S.k j ^ 2))
      (fun t => evD S t.1 t.2.1 t.2.2)

/-- The first three numbers of `eq:shift-domain` as a seminorm. -/
def sem1 : Seminorm ℂ (Form1 N (SequenceAverages.N0 S)) :=
  semB S X j ⊔ supSem (T := (Fin 4 × Fin 4) × Fine × Fine)
    (fun t => condW (pairBox S (squareOffsets t.1.1 t.1.2) (squareOffsets_nonempty _ _) t.2.1 t.2.2 ⊆ X ∧ t.2.1 ≠ t.2.2 ∧
      Blocks.d1 t.2.1 t.2.2 ≤ S.L ^ j) (holW S j β t.2.1 t.2.2))
    (fun t => evD S t.1.1 t.1.2 t.2.2 - evD S t.1.1 t.1.2 t.2.1)

/-- The two numbers of a `0`-form as a seminorm. -/
def sem0 : Seminorm ℂ (Form0 N (SequenceAverages.N0 S)) :=
  supSem (T := Fine) (fun x => condW (x ∈ fineSet S X) (sp S.L S.k j ^ 2)) (fun x => ev0 S x) ⊔
    supSem (T := Fine × Fine) (fun t => condW (pairBox S siteOffsets siteOffsets_nonempty t.1 t.2 ⊆ X ∧ t.1 ≠ t.2 ∧
      Blocks.d1 t.1 t.2 ≤ S.L ^ j) (holW S j β t.1 t.2)) (fun t => ev0 S t.2 - ev0 S t.1)

/-- The two numbers of a `2`-form as a seminorm. -/
def sem2 : Seminorm ℂ (Form2 N (SequenceAverages.N0 S)) :=
  supSem (T := Fin 4 × Fin 4 × Fine) (fun t => condW (t.1 ≠ t.2.1 ∧ PlaqIn (fineSet S X) t.1 t.2.1 t.2.2)
    (sp S.L S.k j ^ 2)) (fun t => ev2 S t.1 t.2.1 t.2.2) ⊔
    supSem (T := (Fin 4 × Fin 4) × Fine × Fine)
      (fun t => condW (t.1.1 ≠ t.1.2 ∧ pairBox S (squareOffsets t.1.1 t.1.2) (squareOffsets_nonempty _ _) t.2.1 t.2.2 ⊆ X ∧
        t.2.1 ≠ t.2.2 ∧ Blocks.d1 t.2.1 t.2.2 ≤ S.L ^ j) (holW S j β t.2.1 t.2.2))
      (fun t => ev2 S t.1.1 t.1.2 t.2.2 - ev2 S t.1.1 t.1.2 t.2.1)

/-- The number `ν₃` as a seminorm. -/
def semP : Seminorm ℂ (Form1 N (SequenceAverages.N0 S)) :=
  supSem (T := Fin 4 × Fine) (fun t => condW (IsInteriorBond S (fineSet S X) t.1 t.2) (sp S.L S.k j ^ 3))
    (fun t => ev1 S t.1 t.2)

variable {S X j β}

lemma holW_nonneg (x x' : Fine) : 0 ≤ holW S j β x x' :=
  mul_nonneg (sq_nonneg _) (Real.rpow_nonneg (div_nonneg (Nat.cast_nonneg _) (pow_nonneg (Nat.cast_nonneg _) _)) _)

lemma holW_mul_le_iff {x x' : Fine} (hne : x ≠ x') {r a : ℝ} :
    holW S j β x x' * r ≤ a ↔ r ≤ a / sp S.L S.k j ^ 2 * ((Blocks.d1 x x' : ℝ) / (S.L : ℝ) ^ j) ^ β := by
  have hs := Lattices.sp_pos (k := S.k) S.Lpos j
  have hLj : (0 : ℝ) < (S.L : ℝ) ^ j := pow_pos (by exact_mod_cast S.Lpos) j
  have hd0 : (0 : ℝ) < (Blocks.d1 x x' : ℝ) := by exact_mod_cast Transports.d1_pos hne
  have h1 : 0 < ((Blocks.d1 x x' : ℝ) / (S.L : ℝ) ^ j) ^ β := Real.rpow_pos_of_pos (div_pos hd0 hLj) _
  rw [holW, Real.rpow_neg (div_pos hd0 hLj).le, div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
  have e : sp S.L S.k j ^ 2 * (((Blocks.d1 x x' : ℝ) / (S.L : ℝ) ^ j) ^ β)⁻¹ * r =
      r * sp S.L S.k j ^ 2 / ((Blocks.d1 x x' : ℝ) / (S.L : ℝ) ^ j) ^ β := by rw [div_eq_mul_inv]; ring
  rw [e, div_le_iff₀ h1]

theorem semB_le_iff {h : ℝ} (hh : 0 ≤ h) {B : Form1 N (SequenceAverages.N0 S)} : semB S X j B ≤ h ↔ Lip1 S X j h B := by
  have hs := Lattices.sp_pos (k := S.k) S.Lpos j
  rw [semB, Seminorm.sup_apply, sup_le_iff, supSem_le_iff hh, supSem_le_iff hh]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨fun ν x hx => (condW_mul_le_iff hs.le hh).1 (h1 (ν, x)) hx,
      fun μ ν x hx => (condW_mul_le_iff (by positivity) hh).1 (h2 (μ, ν, x)) hx⟩
  · rintro ⟨h1, h2⟩
    exact ⟨fun t => (condW_mul_le_iff hs.le hh).2 (h1 t.1 t.2),
      fun t => (condW_mul_le_iff (by positivity) hh).2 (h2 t.1 t.2.1 t.2.2)⟩

theorem sem1_le_iff {h : ℝ} (hh : 0 ≤ h) {A : Form1 N (SequenceAverages.N0 S)} :
    sem1 S X j β A ≤ h ↔ Flat1 S X j β h A := by
  rw [sem1, Seminorm.sup_apply, sup_le_iff, semB_le_iff hh, supSem_le_iff hh]
  constructor
  · rintro ⟨⟨h1, h2⟩, h3⟩
    exact ⟨h1, h2, fun μ ν x x' hb hne hd => (holW_mul_le_iff hne).1
      ((condW_mul_le_iff (holW_nonneg _ _) hh).1 (h3 ((μ, ν), x, x')) ⟨hb, hne, hd⟩)⟩
  · rintro ⟨h1, h2, h3⟩
    exact ⟨⟨h1, h2⟩, fun t => (condW_mul_le_iff (holW_nonneg _ _) hh).2 fun ht =>
      (holW_mul_le_iff ht.2.1).2 (h3 t.1.1 t.1.2 t.2.1 t.2.2 ht.1 ht.2.1 ht.2.2)⟩

theorem sem0_le_iff {h : ℝ} (hh : 0 ≤ h) {ψ : Form0 N (SequenceAverages.N0 S)} :
    sem0 S X j β ψ ≤ h ↔ Flat0 S X j β h ψ := by
  rw [sem0, Seminorm.sup_apply, sup_le_iff, supSem_le_iff hh, supSem_le_iff hh]
  constructor
  · rintro ⟨h1, h3⟩
    exact ⟨fun x hx => (condW_mul_le_iff (by positivity) hh).1 (h1 x) hx, fun x x' hb hne hd => (holW_mul_le_iff hne).1
      ((condW_mul_le_iff (holW_nonneg _ _) hh).1 (h3 (x, x')) ⟨hb, hne, hd⟩)⟩
  · rintro ⟨h1, h3⟩
    exact ⟨fun x => (condW_mul_le_iff (by positivity) hh).2 (h1 x), fun t =>
      (condW_mul_le_iff (holW_nonneg _ _) hh).2 fun ht => (holW_mul_le_iff ht.2.1).2 (h3 t.1 t.2 ht.1 ht.2.1 ht.2.2)⟩

theorem sem2_le_iff {h : ℝ} (hh : 0 ≤ h) {K : Form2 N (SequenceAverages.N0 S)} :
    sem2 S X j β K ≤ h ↔ Flat2 S X j β h K := by
  rw [sem2, Seminorm.sup_apply, sup_le_iff, supSem_le_iff hh, supSem_le_iff hh]
  constructor
  · rintro ⟨h1, h3⟩
    exact ⟨fun μ ν x hμν hx => (condW_mul_le_iff (by positivity) hh).1 (h1 (μ, ν, x)) ⟨hμν, hx⟩,
      fun μ ν hμν x x' hb hne hd => (holW_mul_le_iff hne).1
        ((condW_mul_le_iff (holW_nonneg _ _) hh).1 (h3 ((μ, ν), x, x')) ⟨hμν, hb, hne, hd⟩)⟩
  · rintro ⟨h1, h3⟩
    exact ⟨fun t => (condW_mul_le_iff (by positivity) hh).2 fun ht => h1 t.1 t.2.1 t.2.2 ht.1 ht.2, fun t =>
      (condW_mul_le_iff (holW_nonneg _ _) hh).2 fun ht =>
        (holW_mul_le_iff ht.2.2.1).2 (h3 t.1.1 t.1.2 ht.1 t.2.1 t.2.2 ht.2.1 ht.2.2.1 ht.2.2.2)⟩

theorem semP_le_iff {h : ℝ} (hh : 0 ≤ h) {p : Form1 N (SequenceAverages.N0 S)} :
    semP S X j p ≤ h ↔ ∀ μ x, IsInteriorBond S (fineSet S X) μ x → sp S.L S.k j ^ 3 * ‖p μ x‖ ≤ h := by
  have hs := Lattices.sp_pos (k := S.k) S.Lpos j
  rw [semP, supSem_le_iff hh]
  exact ⟨fun h1 μ x hx => (condW_mul_le_iff (by positivity) hh).1 (h1 (μ, x)) hx,
    fun h1 t => (condW_mul_le_iff (by positivity) hh).2 (h1 t.1 t.2)⟩

end Numbers

/-! ### The space of the quintuples -/

section Coordinates

variable {N : ℕ} {G : GaugeGroup N} (hG : G.LieInput) (S : SeqDom) (X : Set (Tor (ellT S.L S.mT))) (j : ℕ) (β : ℝ)
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "Fine" => Site (SequenceAverages.N0 S)

/-- The entries of a quintuple: the bonds for `𝔄` and for `𝐁`, the plaquettes, the sites, the bonds for `p`. -/
abbrev QIdx (S : SeqDom) : Type := (Fin 4 × Site (SequenceAverages.N0 S)) ⊕ (Fin 4 × Site (SequenceAverages.N0 S)) ⊕
  (Fin 4 × Fin 4 × Site (SequenceAverages.N0 S)) ⊕ Site (SequenceAverages.N0 S) ⊕ (Fin 4 × Site (SequenceAverages.N0 S))

/-- **The space `𝓕_Z`** of the quintuples with values in `𝔤^c`. -/
abbrev QCoord : Type := QIdx S → G.lieCSubmodule hG

/-- The evaluation of an entry. -/
def evQ (i : QIdx S) : QCoord hG S →ₗ[ℂ] Mat := (G.lieCSubmodule hG).subtype ∘ₗ LinearMap.proj i

/-- The entry `𝔄`. -/
def prA : QCoord hG S →ₗ[ℂ] Form1 N (SequenceAverages.N0 S) :=
  LinearMap.pi fun ν => LinearMap.pi fun x => evQ hG S (Sum.inl (ν, x))

/-- The entry `𝐁`. -/
def prB : QCoord hG S →ₗ[ℂ] Form1 N (SequenceAverages.N0 S) :=
  LinearMap.pi fun ν => LinearMap.pi fun x => evQ hG S (Sum.inr (Sum.inl (ν, x)))

/-- The entry `K`, antisymmetric in the two directions. -/
def prK : QCoord hG S →ₗ[ℂ] Form2 N (SequenceAverages.N0 S) :=
  LinearMap.pi fun μ => LinearMap.pi fun ν => LinearMap.pi fun x => (1 / 2 : ℂ) •
    (evQ hG S (Sum.inr (Sum.inr (Sum.inl (μ, ν, x)))) - evQ hG S (Sum.inr (Sum.inr (Sum.inl (ν, μ, x)))))

/-- The entry `ψ`. -/
def prψ : QCoord hG S →ₗ[ℂ] Form0 N (SequenceAverages.N0 S) :=
  LinearMap.pi fun x => evQ hG S (Sum.inr (Sum.inr (Sum.inr (Sum.inl x))))

/-- The entry `p`. -/
def prp : QCoord hG S →ₗ[ℂ] Form1 N (SequenceAverages.N0 S) :=
  LinearMap.pi fun ν => LinearMap.pi fun x => evQ hG S (Sum.inr (Sum.inr (Sum.inr (Sum.inr (ν, x)))))

/-- The quintuple of the coordinates. -/
def QCoord.toQuint (P : QCoord hG S) : Quint N (SequenceAverages.N0 S) := ⟨prA hG S P, prB hG S P, prK hG S P, prψ hG S P, prp hG S P⟩

/-- The weights of the four numbers in `𝒩_Z`, `eq:trivial-coordinates-norm`: with the radii of the core they are
`1/ρ_{2,j}`, `L⁴/ρ_{2,j+2}`, `L⁶C_J/ρ_{0,j+2}`, and `2L⁶C_J/ρ_{0,j+2}`. -/
structure QWeights where
  w₁ : ℝ≥0
  w₂ : ℝ≥0
  w₃ : ℝ≥0
  w₄ : ℝ≥0

/-- **The number `𝒩_Z(P)`**, `eq:trivial-coordinates-norm`. -/
def semZ (w : QWeights) : Seminorm ℂ (QCoord hG S) :=
  (w.w₁ • (sem1 S X j β).comp (prA hG S) ⊔ w.w₁ • (sem0 S X j β).comp (prψ hG S)) ⊔
    (w.w₂ • (semB S X j).comp (prB hG S) ⊔ (w.w₃ • (semP S X j).comp (prp hG S) ⊔ w.w₄ • (sem2 S X j β).comp (prK hG S)))

variable {hG S X j β}

theorem semZ_le_iff {w : QWeights} {P : QCoord hG S} {a : ℝ} :
    semZ hG S X j β w P ≤ a ↔ (w.w₁ * sem1 S X j β (prA hG S P) ≤ a ∧ w.w₁ * sem0 S X j β (prψ hG S P) ≤ a) ∧
      w.w₂ * semB S X j (prB hG S P) ≤ a ∧ w.w₃ * semP S X j (prp hG S P) ≤ a ∧
        w.w₄ * sem2 S X j β (prK hG S P) ≤ a := by
  rw [semZ, Seminorm.sup_apply, Seminorm.sup_apply, Seminorm.sup_apply, Seminorm.sup_apply, sup_le_iff, sup_le_iff,
    sup_le_iff, sup_le_iff]
  rfl

/-- The coordinates of a quintuple, its entries projected onto `𝔤^c`. -/
def QCoord.ofQuint (P : Quint N (SequenceAverages.N0 S)) : QCoord hG S
  | Sum.inl (ν, x) => JacZ.projC hG (P.A ν x)
  | Sum.inr (Sum.inl (ν, x)) => JacZ.projC hG (P.B ν x)
  | Sum.inr (Sum.inr (Sum.inl (μ, ν, x))) => JacZ.projC hG (P.K μ ν x)
  | Sum.inr (Sum.inr (Sum.inr (Sum.inl x))) => JacZ.projC hG (P.ψ x)
  | Sum.inr (Sum.inr (Sum.inr (Sum.inr (ν, x)))) => JacZ.projC hG (P.p ν x)

/-- The quintuples with values in `𝔤^c`, with an antisymmetric `2`-form. -/
structure Quint.InLie {n : ℕ} (G : GaugeGroup N) (P : Quint N n) : Prop where
  A : ∀ ν x, P.A ν x ∈ G.lieC
  B : ∀ ν x, P.B ν x ∈ G.lieC
  K : ∀ μ ν x, P.K μ ν x ∈ G.lieC
  ψ : ∀ x, P.ψ x ∈ G.lieC
  p : ∀ ν x, P.p ν x ∈ G.lieC
  skew : ∀ μ ν x, P.K ν μ x = -P.K μ ν x

theorem QCoord.toQuint_ofQuint {P : Quint N (SequenceAverages.N0 S)} (h : P.InLie G) :
    (QCoord.ofQuint (hG := hG) P).toQuint = P := by
  have hp : ∀ {Y : Mat}, Y ∈ G.lieC → ((JacZ.projC hG Y : G.lieCSubmodule hG) : Mat) = Y := fun {Y} hY =>
    congrArg Subtype.val (JacZ.projC_mem hG ⟨Y, hY⟩)
  have e3 : prK hG S (QCoord.ofQuint (hG := hG) P) = P.K := by
    funext μ ν x
    show (1 / 2 : ℂ) • (((JacZ.projC hG (P.K μ ν x) : G.lieCSubmodule hG) : Mat) -
      ((JacZ.projC hG (P.K ν μ x) : G.lieCSubmodule hG) : Mat)) = P.K μ ν x
    rw [hp (h.K _ _ _), hp (h.K _ _ _), h.skew μ ν x, sub_neg_eq_add, ← two_smul ℂ, smul_smul]
    norm_num
  have e1 : prA hG S (QCoord.ofQuint (hG := hG) P) = P.A := funext fun ν => funext fun x => hp (h.A ν x)
  have e2 : prB hG S (QCoord.ofQuint (hG := hG) P) = P.B := funext fun ν => funext fun x => hp (h.B ν x)
  have e4 : prψ hG S (QCoord.ofQuint (hG := hG) P) = P.ψ := funext fun x => hp (h.ψ x)
  have e5 : prp hG S (QCoord.ofQuint (hG := hG) P) = P.p := funext fun ν => funext fun x => hp (h.p ν x)
  unfold QCoord.toQuint
  rw [e1, e2, e3, e4, e5]

/-- A family of quintuples is analytic at a point if its entries are. -/
structure AnQuint {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {n : ℕ} (P : E → Quint N n) (e : E) : Prop where
  A : ∀ ν x, AnalyticAt ℂ (fun e => (P e).A ν x) e
  B : ∀ ν x, AnalyticAt ℂ (fun e => (P e).B ν x) e
  K : ∀ μ ν x, AnalyticAt ℂ (fun e => (P e).K μ ν x) e
  ψ : ∀ x, AnalyticAt ℂ (fun e => (P e).ψ x) e
  p : ∀ ν x, AnalyticAt ℂ (fun e => (P e).p ν x) e

theorem AnQuint.ofQuint {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {P : E → Quint N (SequenceAverages.N0 S)} {e : E} (h : AnQuint P e) :
    AnalyticAt ℂ (fun e => QCoord.ofQuint (hG := hG) (P e)) e := by
  have key : ∀ {f : E → Mat}, AnalyticAt ℂ f e → AnalyticAt ℂ (fun e => JacZ.projC hG (f e)) e := fun {f} hf =>
    ((JacZ.projC hG).analyticAt (f e)).comp hf
  refine analyticAt_pi_iff.2 fun i => ?_
  match i with
  | Sum.inl (ν, x) => exact key (h.A ν x)
  | Sum.inr (Sum.inl (ν, x)) => exact key (h.B ν x)
  | Sum.inr (Sum.inr (Sum.inl (μ, ν, x))) => exact key (h.K μ ν x)
  | Sum.inr (Sum.inr (Sum.inr (Sum.inl x))) => exact key (h.ψ x)
  | Sum.inr (Sum.inr (Sum.inr (Sum.inr (ν, x)))) => exact key (h.p ν x)

/-- The coordinates of a real quintuple, transformed by a constant `w` in `G`. -/
theorem QCoord.toQuint_adField (w : G.carrier) (B : QIdx S → LieSpace hG) :
    QCoord.toQuint (hG := hG) (S := S) (realField hG (QIdx S) (adField hG (QIdx S) w B)) =
      (QCoord.toQuint (hG := hG) (S := S) (realField hG (QIdx S) B)).ad (w : (Mat)ˣ) := by
  have e : ∀ i, evQ hG S i (realField hG (QIdx S) (adField hG (QIdx S) w B)) =
      Ad (w : (Mat)ˣ) (evQ hG S i (realField hG (QIdx S) B)) := fun i => by
    show ((LieSpace.toLieC hG (adField hG (QIdx S) w B i) : G.lieCSubmodule hG) : Mat) =
      Ad _ ((LieSpace.toLieC hG (B i) : G.lieCSubmodule hG) : Mat)
    rw [LieSpace.coe_toLieC, LieSpace.coe_toLieC, adField_apply]
    rfl
  have h1 : prA hG S (realField hG (QIdx S) (adField hG (QIdx S) w B)) = AdF1 (fun _ => (w : (Mat)ˣ)) (prA hG S (realField hG (QIdx S) B)) :=
    funext fun ν => funext fun x => e _
  have h2 : prB hG S (realField hG (QIdx S) (adField hG (QIdx S) w B)) = AdF1 (fun _ => (w : (Mat)ˣ)) (prB hG S (realField hG (QIdx S) B)) :=
    funext fun ν => funext fun x => e _
  have h3 : prK hG S (realField hG (QIdx S) (adField hG (QIdx S) w B)) = AdF2 (fun _ => (w : (Mat)ˣ)) (prK hG S (realField hG (QIdx S) B)) :=
    funext fun μ => funext fun ν => funext fun x => by
      show (1 / 2 : ℂ) • (evQ hG S _ _ - evQ hG S _ _) = Ad _ ((1 / 2 : ℂ) • (evQ hG S _ _ - evQ hG S _ _))
      rw [e, e, Ad_smul, Ad_sub]
  have h4 : prψ hG S (realField hG (QIdx S) (adField hG (QIdx S) w B)) = AdF0 (fun _ => (w : (Mat)ˣ)) (prψ hG S (realField hG (QIdx S) B)) :=
    funext fun x => e _
  have h5 : prp hG S (realField hG (QIdx S) (adField hG (QIdx S) w B)) = AdF1 (fun _ => (w : (Mat)ˣ)) (prp hG S (realField hG (QIdx S) B)) :=
    funext fun ν => funext fun x => e _
  unfold QCoord.toQuint Quint.ad
  rw [h1, h2, h3, h4, h5]

/-- A configuration with values in `G` and a `1`-form with values in `𝔤`. -/
structure IsRealPair (G : GaugeGroup N) {n : ℕ} (q : Config N n × Form1 N n) : Prop where
  cfg : ∀ μ x, q.1 μ x ∈ G.carrier
  second : ∀ μ x, q.2 μ x ∈ G.lie

/-- `e^{ia𝐀}U` has a value in `G` at a bond where `𝐀` has a value in `𝔤` and `U` one in `G`. -/
theorem expMul_apply_mem_carrier {n : ℕ} (a : ℝ) {A : Form1 N n} {U : Config N n} {μ : Fin 4}
    {x : Site n} (hA : A μ x ∈ G.lie) (hU : U μ x ∈ G.carrier) :
    expMul (a : ℂ) A U μ x ∈ G.carrier := by
  refine G.carrier.mul_mem ?_ hU
  have h := RetainedSmallField.expU_mem_of_lie (G.smul_mem_lie hA a)
  rwa [smul_smul] at h

/-- `e^{ia𝐀}U` has values in `G` for a real field and a gauge field. -/
theorem expMul_mem_carrier {n : ℕ} [NeZero n] (a : ℝ) {A : Form1 N n} {U : Config N n}
    (hA : ∀ μ x, A μ x ∈ G.lie) (hU : ∀ μ x, U μ x ∈ G.carrier) (μ : Fin 4) (x : Site n) :
    expMul (a : ℂ) A U μ x ∈ G.carrier :=
  expMul_apply_mem_carrier a (hA μ x) (hU μ x)

/-- **The pair of a real quintuple is real.** -/
theorem Quint.isRealPair {n : ℕ} [NeZero n] (hG : G.LieInput) (a : ℝ) {P : Quint N n} (hA : ∀ ν x, P.A ν x ∈ G.lie)
    (hB : ∀ ν x, P.B ν x ∈ G.lie) (hK : ∀ μ ν x, P.K μ ν x ∈ G.lie) (hψ : ∀ x, P.ψ x ∈ G.lie)
    (hp : ∀ ν x, P.p ν x ∈ G.lie) : IsRealPair G (P.cfg (a : ℂ), P.second (a : ℂ) hG) := by
  have h1 : ∀ μ x, (1 : Config N n) μ x ∈ G.carrier := fun _ _ => G.carrier.one_mem
  have h2 := expMul_mem_carrier a hB h1
  have h3 := expMul_mem_carrier a hA h2
  have hs : ∀ (r : ℝ) {Y : Mat}, Y ∈ G.lie → ((r : ℝ) : ℂ) • Y ∈ G.lie := fun r Y hY =>
    G.smul_mem_lie hY r
  have hsub : ∀ {Y Z : Mat}, Y ∈ G.lie → Z ∈ G.lie → Y - Z ∈ G.lie := fun hY hZ => by
    have := hG.add_mem _ hY _ (G.neg_mem_lie hZ)
    rwa [← sub_eq_add_neg] at this
  refine ⟨h3, fun μ x => ?_⟩
  have d1 : Ds2 (a : ℂ) 1 P.K μ x ∈ G.lie := by
    unfold Ds2
    refine Finset.sum_induction _ (· ∈ G.lie) (fun a b ha hb => hG.add_mem a ha b hb) G.zero_mem_lie fun ν _ => ?_
    split_ifs
    · have e : Dbw (a : ℂ) 1 ν (P.K ν μ) x = ((a⁻¹ : ℝ) : ℂ) • (P.K ν μ (x - unit n ν) - P.K ν μ x) := by
        rw [Dbw]
        have v : (1 : Config N n).val ⟨x, ν, false⟩ = 1 := inv_one
        rw [v, Ad_one]; push_cast; rfl
      rw [e]; exact hs _ (hsub (hK _ _ _) (hK _ _ _))
    · exact G.zero_mem_lie
  have d2 : D0 (a : ℂ) (P.base (a : ℂ)) P.ψ μ x ∈ G.lie := by
    have e : D0 (a : ℂ) (P.base (a : ℂ)) P.ψ μ x =
        ((a⁻¹ : ℝ) : ℂ) • (Ad (P.base (a : ℂ) μ x) (P.ψ (x + unit n μ)) - P.ψ x) := by
      rw [D0, Dfw]; push_cast; rfl
    rw [e]; exact hs _ (hsub (G.Ad_mem_lie (h2 μ x) (hψ _)) (hψ _))
  exact hG.add_mem _ (hsub (hG.add_mem _ (hG.add_mem _ (hp μ x) _ d1) _ (current_mem_lie hG a h3 μ x))
    (current_mem_lie hG a h2 μ x)) _ d2

/-- **A function of the pairs which is holomorphic, bounded, and invariant at the pairs of the coordinates** with
`𝒩_Z < 1`: the set `𝔇` of pairs contains these pairs, `f` is holomorphic in the coordinates there and bounded by `ϱ`, it
takes the same value at a real pair of `𝔇` and at a pair of `𝔇` which is, on the bonds of `X` and with its second entry at
the interior bonds, the transform of the first by a gauge transformation with values in `G`. -/
structure TrivTerm (hG : G.LieInput) (X : Set (Tor (ellT S.L S.mT))) (j : ℕ) (β : ℝ) (w : QWeights)
    (𝔇 : Set (Config N (SequenceAverages.N0 S) × Form1 N (SequenceAverages.N0 S)))
    (f : Config N (SequenceAverages.N0 S) × Form1 N (SequenceAverages.N0 S) → ℂ) (ϱ : ℝ) : Prop where
  mem : ∀ P : QCoord hG S, semZ hG S X j β w P < 1 → (P.toQuint.cfg (aC S), P.toQuint.second (aC S) hG) ∈ 𝔇
  holo : ∀ P : QCoord hG S, semZ hG S X j β w P < 1 →
    AnalyticAt ℂ (fun P : QCoord hG S => f (P.toQuint.cfg (aC S), P.toQuint.second (aC S) hG)) P
  bound : ∀ P : QCoord hG S, semZ hG S X j β w P < 1 → ‖f (P.toQuint.cfg (aC S), P.toQuint.second (aC S) hG)‖ ≤ ϱ
  gauge : ∀ q ∈ 𝔇, ∀ q' ∈ 𝔇, IsRealPair G q → ∀ u : Fine → (Mat)ˣ, (∀ x, u x ∈ G.carrier) →
    (∀ μ, ∀ x ∈ bondsOf (fineSet S X) μ, q'.1 μ x = q.1.gauge u μ x) →
      (∀ μ x, IsInteriorBond S (fineSet S X) μ x → q'.2 μ x = Ad (u x) (q.2 μ x)) → f q' = f q

theorem second_zero : ((0 : QCoord hG S).toQuint.cfg (aC S), (0 : QCoord hG S).toQuint.second (aC S) hG) =
    ((1 : Config N (SequenceAverages.N0 S)), (0 : Form1 N (SequenceAverages.N0 S))) := by
  have e1 : (0 : QCoord hG S).toQuint = ⟨0, 0, 0, 0, 0⟩ := by
    unfold QCoord.toQuint; simp only [map_zero]
  have e2 : ∀ U : Config N (SequenceAverages.N0 S), expMul (aC S) 0 U = U := fun U => by
    funext μ x
    show expU ((Complex.I * aC S) • (0 : Mat)) * U μ x = U μ x
    have : expU (0 : Mat) = 1 := Units.ext (by rw [expU_val, NormedSpace.exp_zero, Units.val_one])
    rw [smul_zero, this, one_mul]
  rw [e1]
  refine Prod.ext ?_ ?_
  · show expMul (aC S) 0 (expMul (aC S) 0 1) = 1
    rw [e2, e2]
  · funext μ x
    show (0 : Mat) + Ds2 (aC S) 1 0 μ x + current (aC S) hG (expMul (aC S) 0 (expMul (aC S) 0 1)) μ x -
      current (aC S) hG (expMul (aC S) 0 1) μ x + D0 (aC S) (expMul (aC S) 0 1) 0 μ x = 0
    have e3 : Ds2 (aC S) (1 : Config N (SequenceAverages.N0 S)) 0 μ x = 0 := by
      simp [Ds2, Dbw, Ad]
    have e4 : D0 (aC S) (1 : Config N (SequenceAverages.N0 S)) 0 μ x = 0 := by simp [D0, Dfw, Ad]
    rw [e2, e2, e3, e4]
    abel

/-- **The second order of a function of the pairs at the trivial pair**: `|f(P) - f(1, 0)| ≤ 8ϱσ²` for
`𝒩_Z(P) ≤ σ ≤ ¼`. -/
theorem TrivTerm.norm_sub_le (hsimple : G.IsSimple) {w : QWeights}
    {𝔇 : Set (Config N (SequenceAverages.N0 S) × Form1 N (SequenceAverages.N0 S))}
    {f : Config N (SequenceAverages.N0 S) × Form1 N (SequenceAverages.N0 S) → ℂ} {ϱ : ℝ}
    (hf : TrivTerm hG X j β w 𝔇 f ϱ) {P : QCoord hG S} {σ : ℝ} (hσ : 0 < σ) (hσ4 : σ ≤ 1 / 4)
    (hP : semZ hG S X j β w P ≤ σ) :
    ‖f (P.toQuint.cfg (aC S), P.toQuint.second (aC S) hG) - f (1, 0)‖ ≤ 8 * ϱ * σ ^ 2 := by
  have h := norm_sub_zero_le_of_adInvariant_seminorm hsimple (semZ hG S X j β w) hf.holo hf.bound
    (fun w' B h1 h2 => by
      have m1 := hf.mem _ h1
      have m2 := hf.mem _ h2
      rw [QCoord.toQuint_adField, Quint.cfg_ad, Quint.second_ad _ hG w'.2] at m2 ⊢
      refine hf.gauge _ m1 _ m2 ?_ (fun _ => (w' : (Mat)ˣ)) (fun _ => w'.2) (fun _ _ _ => rfl) fun _ _ _ => rfl
      have hr : ∀ i, evQ hG S i (realField hG (QIdx S) B) ∈ G.lie := fun i => by
        show ((LieSpace.toLieC hG (B i) : G.lieCSubmodule hG) : Mat) ∈ G.lie
        rw [LieSpace.coe_toLieC]; exact LieSpace.val_mem _
      refine Quint.isRealPair hG (a0 S) (fun _ _ => hr _) (fun _ _ => hr _) (fun μ ν x => ?_) (fun _ => hr _)
        (fun _ _ => hr _)
      have h3 := hG.add_mem _ (hr (Sum.inr (Sum.inr (Sum.inl (μ, ν, x))))) _
        (G.neg_mem_lie (hr (Sum.inr (Sum.inr (Sum.inl (ν, μ, x))))))
      have h4 := G.smul_mem_lie h3 (1 / 2)
      rw [← sub_eq_add_neg] at h4
      have e : (((1 / 2 : ℝ) : ℂ)) = (1 / 2 : ℂ) := by push_cast; rfl
      rw [e] at h4
      exact h4) hσ hσ4 hP
  rwa [second_zero] at h

end Coordinates

end CoreLean.WilsonLoop

end
