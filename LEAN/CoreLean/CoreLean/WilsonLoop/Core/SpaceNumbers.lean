module

public import CoreLean.LR5
public import CoreLean.LADivRestrict
public import CoreLean.CubeBall
public import CoreLean.StepActRepHolo
public import CoreLean.WilsonLoop.Core.SpaceBounds
public import CoreLean.WilsonLoop.Core.BoundarySupport
public import CoreLean.WilsonLoop.Core.CollectedTerms
public import CoreLean.WilsonLoop.Core.CreatedInvariance

/-!
# The hypothesis on the terms of a pair, from the space of pairs

Core (`BALABAN_CORE.tex`) `lem:space-bounds`, in the form in which `prop:r-potentials-pairs` uses it: a pair with the conditions
(i)–(iii) of `def:pair-space` at the scale `n + 1` on a union `Y` of cubes of `π_{n+1}` has, in the unit `a_n`, the numbers `BaseNums` of
its forms on every subset of `Y`, and its real part has a gauge `GaugeOn` on every union of `2⁴` cubes of `π_n` in `Y`.

* `restrictPairTo_self`, `restrictRealTo_self`, `restrictFormTo_self`: the restriction to the set itself.
* `pairForms`, `PairConditions.pairForms_spec`, `PairConditions.exists_baseForms`: the forms and their numbers; `BaseNums.finer`: the numbers at the
  finer scale.
* `octantBox`, `mem_octantBox`, `octantBox_pairBox`: the box of the covering space over `2⁴` cubes of `π_n`.
* `exists_gaugeOn_octant`: the gauge on it, carried to the torus.
* `PairConditions.exists_spaceNumbers`: `lem:space-bounds` for the terms whose cubes lie in `Y`, in the form of the clauses `cfg`, `second`,
  `nums`, and `gauge` of `PairTerm`.
-/

@[expose] public section

open Finset Set
open scoped Classical Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open RetainedUnit Lattices SeqDom SequenceAverages PairConcrete WalkFamilies WalkLocal RetainedVariational SequenceOperators
  RetainedSmallField RetainedGauge Blocks LatticePaths

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} {hG : G.LieInput} {S : SeqDom} {n : ℕ} {Q : PairSetting hG S}
  {Y : Set (Tor (ellT S.L S.mT))} {α₀ α₁ γ₀ : ℝ} {q : RetainedSmallField.PairOn (N := N) S Y}
  {U : SupportedConfig S (RetainedSmallField.fineSet S Y) N} {A' : XBonds S Y → Matrix (Fin N) (Fin N) ℂ}

/-! ### The restriction to the set itself -/

omit [NeZero N] in
theorem restrictRealTo_self (U : SupportedConfig S (RetainedSmallField.fineSet S Y) N) : restrictRealTo S Y Y U = U :=
  funext fun b => configValue_on S U b.prop

omit [NeZero N] in
theorem restrictFormTo_self (A' : XBonds S Y → Matrix (Fin N) (Fin N) ℂ) : restrictFormTo S Y Y A' = A' :=
  funext fun b => formValue_on S A' b.prop

omit [NeZero N] in
theorem restrictPairTo_self (q : RetainedSmallField.PairOn (N := N) S Y) : restrictPairTo S Y Y q = q :=
  Prod.ext (funext fun b => configValue_on S q.1 b.prop) (funext fun b => formValue_on S q.2 b.prop)

/-! ### The forms and their numbers -/

/-- The forms `(A', K, ψ, p)` of a pair on `Y`, continued by zero. -/
def pairForms (S : SeqDom) (Y : Set (Tor (ellT S.L S.mT))) (A' : XBonds S Y → Matrix (Fin N) (Fin N) ℂ) (K : Form2 N (SequenceAverages.N0 S))
    (ψ : Form0 N (SequenceAverages.N0 S)) (p : Form1 N (SequenceAverages.N0 S)) : BaseForms N S :=
  ⟨formValue S Y A', fun μ ν x => if μ ≠ ν ∧ PlaqIn (RetainedSmallField.fineSet S Y) μ ν x then K μ ν x else 0,
    fun x => if x ∈ RetainedSmallField.fineSet S Y then ψ x else 0,
    fun μ x => if IsInteriorBond S (RetainedSmallField.fineSet S Y) μ x then p μ x else 0, 0⟩

/-- **The forms of a pair with the conditions (i)–(iii) of the pair space at the scale `n`**, for given forms of its second entry: they give
the pair on `Y` and have the numbers of the conditions on every subset of `Y`. -/
theorem PairConditions.pairForms_spec (h : PairConditions Q n Y α₀ α₁ γ₀ q U A') (hγ : 0 ≤ γ₀) {K : Form2 N (SequenceAverages.N0 S)}
    {ψ : Form0 N (SequenceAverages.N0 S)} {p : Form1 N (SequenceAverages.N0 S)}
    (hD : DivergenceFormsOn S hG Q.βd Y (supportedConfigValue S (RetainedSmallField.fineSet S Y) U) n γ₀ (formValue S Y q.2) K ψ p)
    (hn : 2 * (S.L ^ n + 2) < SequenceAverages.N0 S) :
    (∀ μ, ∀ x ∈ bondsOf (RetainedSmallField.fineSet S Y) μ,
        pairConfig S q μ x = (pairForms S Y A' K ψ p).cfg (supportedConfigValue S (RetainedSmallField.fineSet S Y) U) μ x) ∧
      (∀ μ x, IsInteriorBond S (RetainedSmallField.fineSet S Y) μ x →
        formValue S Y q.2 μ x = (pairForms S Y A' K ψ p).second (supportedConfigValue S (RetainedSmallField.fineSet S Y) U) μ x) ∧
      ∀ X ⊆ Y, BaseNums G S X n Q.βd (max α₁ γ₀) (supportedConfigValue S (RetainedSmallField.fineSet S Y) U)
        (pairForms S Y A' K ψ p) := by
  obtain ⟨V, hV⟩ : ∃ V, V = supportedConfigValue S (RetainedSmallField.fineSet S Y) U := ⟨_, rfl⟩
  have hs := Lattices.sp_pos (k := S.k) S.Lpos n
  obtain ⟨W, hW⟩ : ∃ W, W = RetainedSmallField.fineSet S Y := ⟨_, rfl⟩
  rw [← hV] at hD
  obtain ⟨P, hP⟩ : ∃ P : BaseForms N S, P = pairForms S Y A' K ψ p := ⟨_, rfl⟩
  rw [← hP]
  have hP : P = ⟨formValue S Y A', fun μ ν x => if μ ≠ ν ∧ PlaqIn W μ ν x then K μ ν x else 0,
    fun x => if x ∈ W then ψ x else 0, fun μ x => if IsInteriorBond S W μ x then p μ x else 0, 0⟩ := by rw [hW]; exact hP
  have eA : P.A = formValue S Y A' := by rw [hP]
  have eK : ∀ μ ν x, μ ≠ ν → PlaqIn W μ ν x → P.K μ ν x = K μ ν x := fun μ ν x h1 h2 => by rw [hP]; exact ite_eq_left ⟨h1, h2⟩
  have eK0 : ∀ μ ν x, ¬ (μ ≠ ν ∧ PlaqIn W μ ν x) → P.K μ ν x = 0 := fun μ ν x h1 => by rw [hP]; exact ite_eq_right h1
  have eψ : ∀ x ∈ W, P.ψ x = ψ x := fun x h1 => by rw [hP]; exact ite_eq_left h1
  have eψ0 : ∀ x, x ∉ W → P.ψ x = 0 := fun x h1 => by rw [hP]; exact ite_eq_right h1
  have ep : ∀ μ x, IsInteriorBond S W μ x → P.p μ x = p μ x := fun μ x h1 => by rw [hP]; exact ite_eq_left h1
  have ep0 : ∀ μ x, ¬ IsInteriorBond S W μ x → P.p μ x = 0 := fun μ x h1 => by rw [hP]; exact ite_eq_right h1
  clear hP
  subst hW
  rw [← hV]
  refine ⟨fun μ x hx => ?_, fun μ x hx => ?_, fun X hX => ?_⟩
  · have e1 : pairConfig S q μ x = q.1 ⟨(μ, x), hx⟩ := configValue_on S q.1 hx
    have e2 : V μ x = U ⟨(μ, x), hx⟩ := by rw [hV]; exact configValue_on S U hx
    have e3 : P.A μ x = A' ⟨(μ, x), hx⟩ := by rw [eA]; exact formValue_on S A' hx
    rw [e1, h.rep]
    show _ = expU _ * V μ x
    rw [e2, e3]
  · rw [hD.eq μ x hx]
    show _ = Ds2 (aC S) V P.K μ x + D0 (aC S) V P.ψ μ x + P.p μ x
    have h1 : Ds2 (aC S) V P.K μ x = Ds2 (aC S) V K μ x := by
      unfold Ds2
      refine Finset.sum_congr rfl fun ν _ => ?_
      split_ifs with hνμ
      · obtain ⟨p1, p2⟩ := hx.2 ν hνμ
        unfold Dbw
        rw [eK ν μ x hνμ (RetainedSmallField.plaqIn_swap p1), eK ν μ _ hνμ (RetainedSmallField.plaqIn_swap p2)]
      · rfl
    have h2 : D0 (aC S) V P.ψ μ x = D0 (aC S) V ψ μ x := by
      unfold D0 Dfw
      rw [eψ _ hx.1.1, eψ _ hx.1.2]
    rw [h1, h2, ep μ x hx]
  · have hXW : RetainedSmallField.fineSet S X ⊆ RetainedSmallField.fineSet S Y := preimage_mono hX
    have hpl : ∀ {μ ν x}, PlaqIn (RetainedSmallField.fineSet S X) μ ν x → PlaqIn (RetainedSmallField.fineSet S Y) μ ν x :=
      fun hp => plaqIn_mono S hXW hp
    have z1 : (0 : Matrix (Fin N) (Fin N) ℂ) ∈ G.lieC := (G.lieCSubmodule hG).zero_mem
    have b1 : α₁ ≤ max α₁ γ₀ := le_max_left _ _
    have b2 : γ₀ ≤ max α₁ γ₀ := le_max_right _ _
    refine ⟨fun μ x => ?_, fun μ ν x => ?_, fun x => ?_, fun μ x => ?_, fun μ ν x => ?_, hγ.trans b2, fun μ x hx => ?_,
      fun μ ν x hx => ?_, fun μ ν x hne hx => ?_, fun μ ν x x' γ hne hb hxx hd hs' => ?_, fun x hx => ?_,
      fun x x' γ hb hxx hd hs' => ?_, fun μ x hx => ?_⟩
    · rw [eA]
      by_cases hx : (μ, x) ∈ supportBondSet S (RetainedSmallField.fineSet S Y)
      · rw [formValue_on S A' hx]; exact h.form_mem _
      · have : formValue S Y A' μ x = 0 := dite_eq_right hx
        rw [this]; exact z1
    · by_cases hx : μ ≠ ν ∧ PlaqIn (RetainedSmallField.fineSet S Y) μ ν x
      · rw [eK μ ν x hx.1 hx.2]; exact hD.K_mem μ ν x hx.1 hx.2
      · rw [eK0 μ ν x hx]; exact z1
    · by_cases hx : x ∈ RetainedSmallField.fineSet S Y
      · rw [eψ x hx]; exact hD.ψ_mem x hx
      · rw [eψ0 x hx]; exact z1
    · by_cases hx : IsInteriorBond S (RetainedSmallField.fineSet S Y) μ x
      · rw [ep μ x hx]; exact hD.p_mem μ x hx
      · rw [ep0 μ x hx]; exact z1
    · by_cases hx : μ ≠ ν ∧ PlaqIn (RetainedSmallField.fineSet S Y) μ ν x
      · rw [eK μ ν x hx.1 hx.2, eK ν μ x hx.1.symm (RetainedSmallField.plaqIn_swap hx.2)]; exact hD.K_skew μ ν x hx.1 hx.2
      · rw [eK0 μ ν x hx, eK0 ν μ x fun h' => hx ⟨h'.1.symm, RetainedSmallField.plaqIn_swap h'.2⟩, neg_zero]
    · rw [eA]
      have h1 : ‖formValue S Y A' μ x‖ ≤ sup1On S Y (formValue S Y A') :=
        le_supOn (P := fun q : Fin 4 × Site (SequenceAverages.N0 S) => q.2 ∈ bondsOf (RetainedSmallField.fineSet S Y) q.1)
          (f := fun q => ‖formValue S Y A' q.1 q.2‖) (a := (μ, x)) ⟨hXW hx.1, hXW hx.2⟩
      exact ((mul_le_mul_of_nonneg_left h1 hs.le).trans h.form_sup).trans b1
    · rw [eA]
      have h0 := h.form_grad
      rw [← hV] at h0
      have h1 : ‖Transports.gradU (aC S) V (formValue S Y A') (μ, ν) x‖ ≤ supGradOn S Y V (formValue S Y A') :=
        le_supOn (P := fun q : Fin 4 × Fin 4 × Site (SequenceAverages.N0 S) => PlaqIn (RetainedSmallField.fineSet S Y) q.1 q.2.1 q.2.2)
          (f := fun q => ‖Transports.gradU (aC S) V (formValue S Y A') (q.1, q.2.1) q.2.2‖) (a := (μ, ν, x)) (hpl hx)
      exact ((mul_le_mul_of_nonneg_left h1 (pow_pos hs 2).le).trans h0).trans b1
    · rw [eK μ ν x hne (hpl hx)]
      have h1 : ‖K μ ν x‖ ≤ sup2On S Y K :=
        le_supOn (P := fun q : Fin 4 × Fin 4 × Site (SequenceAverages.N0 S) => q.1 ≠ q.2.1 ∧
          PlaqIn (RetainedSmallField.fineSet S Y) q.1 q.2.1 q.2.2) (f := fun q => ‖K q.1 q.2.1 q.2.2‖) (a := (μ, ν, x)) ⟨hne, hpl hx⟩
      exact ((mul_le_mul_of_nonneg_left h1 (pow_pos hs 2).le).trans hD.K_sup).trans b2
    · obtain ⟨p1, p2⟩ := RetainedSmallField.plaqIn_of_box (hb.trans hX) (by omega)
      rw [eK μ ν x hne p1, eK μ ν x' hne p2]
      have h1 := (holderNormOn_le_iff (L := S.L) (j := n) (U := V) (β := Q.βd) (f := fun q : Fin 4 × Fin 4 => K q.1 q.2)
        (P := fun q x x' => q.1 ≠ q.2 ∧ pairBox S (squareOffsets q.1 q.2) (squareOffsets_nonempty _ _) x x' ⊆ Y)
        holderNormOn_nonneg).1 le_rfl (μ, ν) x x' γ
        ⟨hne, hb.trans hX⟩ hxx hd hs'
      exact ((mul_le_mul_of_nonneg_left h1 (pow_pos hs 2).le).trans hD.K_holder).trans b2
    · rw [eψ x (hXW hx)]
      have h1 : ‖ψ x‖ ≤ sup0On S Y ψ :=
        le_supOn (P := fun x : Site (SequenceAverages.N0 S) => x ∈ RetainedSmallField.fineSet S Y) (f := fun x => ‖ψ x‖) (hXW hx)
      exact ((mul_le_mul_of_nonneg_left h1 (pow_pos hs 2).le).trans hD.ψ_sup).trans b2
    · obtain ⟨p1, p2⟩ := sites_of_box (hb.trans hX) (by omega)
      rw [eψ x p1, eψ x' p2]
      have h1 := (holderNormOn_le_iff (L := S.L) (j := n) (U := V) (β := Q.βd) (f := fun _ : Unit => ψ)
        (P := fun _ x x' => pairBox S siteOffsets siteOffsets_nonempty x x' ⊆ Y) holderNormOn_nonneg).1 le_rfl () x x' γ (hb.trans hX) hxx hd hs'
      exact ((mul_le_mul_of_nonneg_left h1 (pow_pos hs 2).le).trans hD.ψ_holder).trans b2
    · have hx' := isInteriorBond_mono hXW hx
      rw [ep μ x hx']
      have h1 : ‖p μ x‖ ≤ supInteriorOn S Y p :=
        le_supOn (P := fun q : Fin 4 × Site (SequenceAverages.N0 S) => IsInteriorBond S (RetainedSmallField.fineSet S Y) q.1 q.2)
          (f := fun q => ‖p q.1 q.2‖) (a := (μ, x)) hx'
      exact ((mul_le_mul_of_nonneg_left h1 (pow_pos hs 3).le).trans hD.p_sup).trans b2

/-- A pair with the conditions (i)–(iii) of the pair space has forms as in `PairConditions.pairForms_spec`. -/
theorem PairConditions.exists_baseForms (h : PairConditions Q n Y α₀ α₁ γ₀ q U A') (hn : 2 * (S.L ^ n + 2) < SequenceAverages.N0 S) :
    ∃ P : BaseForms N S,
      (∀ μ, ∀ x ∈ bondsOf (RetainedSmallField.fineSet S Y) μ,
        pairConfig S q μ x = P.cfg (supportedConfigValue S (RetainedSmallField.fineSet S Y) U) μ x) ∧
      (∀ μ x, IsInteriorBond S (RetainedSmallField.fineSet S Y) μ x →
        formValue S Y q.2 μ x = P.second (supportedConfigValue S (RetainedSmallField.fineSet S Y) U) μ x) ∧
      ∀ X ⊆ Y, BaseNums G S X n Q.βd (max α₁ γ₀) (supportedConfigValue S (RetainedSmallField.fineSet S Y) U) P := by
  obtain ⟨hγ, K, ψ, p, hD⟩ := h.second_size
  exact ⟨_, PairConditions.pairForms_spec h hγ hD hn⟩

/-- **The numbers of the forms at the scale `n`** are at most `1/L` times those at the scale `n + 1`. -/
theorem BaseNums.finer {X : Set (Tor (ellT S.L S.mT))} {β t : ℝ} (hβ : 0 ≤ β) {V : Config N (SequenceAverages.N0 S)} {P : BaseForms N S}
    (h : BaseNums G S X (n + 1) β t V P) : BaseNums G S X n β (t / S.L) V P := by
  have hL : (1 : ℝ) ≤ S.L := by exact_mod_cast S.Lpos
  have hL0 : (0 : ℝ) < S.L := zero_lt_one.trans_le hL
  have hs := Lattices.sp_pos (k := S.k) S.Lpos n
  have e : sp S.L S.k (n + 1) = S.L * sp S.L S.k n := by unfold sp; rw [pow_succ]; ring
  -- a bound in the unit `a_{n+1}` gives one in the unit `a_n`
  have hgo : ∀ {i : ℕ}, 1 ≤ i → ∀ {a b : ℝ}, 0 ≤ a → a ≤ b → sp S.L S.k (n + 1) ^ i * b ≤ t → sp S.L S.k n ^ i * a ≤ t / S.L :=
    fun {i} hi {a b} ha hab hb => by
      rw [le_div_iff₀ hL0]
      refine le_trans ?_ hb
      rw [e, mul_pow]
      have h1 : (S.L : ℝ) ≤ (S.L : ℝ) ^ i := le_self_pow₀ hL (by omega)
      have h2 : sp S.L S.k n ^ i * a ≤ sp S.L S.k n ^ i * b := mul_le_mul_of_nonneg_left hab (pow_pos hs i).le
      have h3 : 0 ≤ sp S.L S.k n ^ i * b := mul_nonneg (pow_pos hs i).le (ha.trans hab)
      calc sp S.L S.k n ^ i * a * S.L ≤ sp S.L S.k n ^ i * b * S.L := mul_le_mul_of_nonneg_right h2 hL0.le
        _ ≤ sp S.L S.k n ^ i * b * (S.L : ℝ) ^ i := mul_le_mul_of_nonneg_left h1 h3
        _ = (S.L : ℝ) ^ i * sp S.L S.k n ^ i * b := by ring
  have hpw : S.L ^ n ≤ S.L ^ (n + 1) := Nat.pow_le_pow_right S.Lpos (Nat.le_succ n)
  -- the weights of the Hölder quotients
  have hw : ∀ {x x' : Site (SequenceAverages.N0 S)}, x ≠ x' → 0 ≤ ((Blocks.d1 x x' : ℝ) / (S.L : ℝ) ^ n) ^ (-β) ∧
      ((Blocks.d1 x x' : ℝ) / (S.L : ℝ) ^ n) ^ (-β) ≤ ((Blocks.d1 x x' : ℝ) / (S.L : ℝ) ^ (n + 1)) ^ (-β) := fun {x x'} hx => by
    have hd : 0 < (Blocks.d1 x x' : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero fun h0 => hx (Transports.eq_of_d1_eq_zero h0)
    refine ⟨Real.rpow_nonneg (by positivity) _, Real.rpow_le_rpow_of_nonpos (by positivity) ?_ (neg_nonpos.2 hβ)⟩
    exact div_le_div_of_nonneg_left hd.le (by positivity) (pow_le_pow_right₀ hL (Nat.le_succ n))
  have h1 : ∀ {a b : ℝ}, 0 ≤ a → a ≤ b → sp S.L S.k (n + 1) * b ≤ t → sp S.L S.k n * a ≤ t / S.L := fun ha hab hb => by
    simpa only [pow_one] using hgo (i := 1) le_rfl ha hab (by simpa only [pow_one] using hb)
  exact ⟨h.A_mem, h.K_mem, h.ψ_mem, h.p_mem, h.skew, div_nonneg h.nonneg hL0.le, fun μ x hx => h1 (norm_nonneg _) le_rfl (h.A_sup μ x hx),
    fun μ ν x hx => hgo (by norm_num) (norm_nonneg _) le_rfl (h.A_grad μ ν x hx),
    fun μ ν x hne hx => hgo (by norm_num) (norm_nonneg _) le_rfl (h.K_sup μ ν x hne hx),
    fun μ ν x x' γ hne hb hxx hd hs' => hgo (by norm_num) (mul_nonneg (hw hxx).1 (norm_nonneg _))
      (mul_le_mul_of_nonneg_right (hw hxx).2 (norm_nonneg _)) (h.K_holder μ ν x x' γ hne hb hxx (hd.trans hpw) hs'),
    fun x hx => hgo (by norm_num) (norm_nonneg _) le_rfl (h.ψ_sup x hx),
    fun x x' γ hb hxx hd hs' => hgo (by norm_num) (mul_nonneg (hw hxx).1 (norm_nonneg _))
      (mul_le_mul_of_nonneg_right (hw hxx).2 (norm_nonneg _)) (h.ψ_holder x x' γ hb hxx (hd.trans hpw) hs'),
    fun μ x hx => hgo (by norm_num) (norm_nonneg _) le_rfl (h.p_sup μ x hx)⟩

/-! ### The box over an octant -/

/-- The box of the covering space over the cubes of `octant c`. -/
def octantBox (c : (scaleGrid S n).Idx) : CoverGridBox := ⟨fun μ => ((c μ).val : ℤ), fun _ => 2, fun _ => two_pos⟩

omit [NeZero N] in
theorem boxWidth_eq_side (hn : n ≤ S.k) : boxWidth S n = (stepGrid S hn).side := (pow_add _ _ _).symm

/-- The fine sites of the box are the points whose cubes have in each direction the index `c_μ` or `c_μ + 1`. -/
theorem mem_octantBox (hn : n ≤ S.k) (c : (scaleGrid S n).Idx) (z : Fin 4 → ℤ) :
    z ∈ (octantBox c).fineSites (boxWidth S n) 0 ↔
      ∀ μ, arcIdx (stepGrid S hn).side (z μ) = ((c μ).val : ℤ) ∨ arcIdx (stepGrid S hn).side (z μ) = ((c μ).val : ℤ) + 1 := by
  rw [boxWidth_eq_side hn]
  obtain ⟨w, hw⟩ : ∃ w, w = (stepGrid S hn).side := ⟨_, rfl⟩
  have hodd : Odd w := hw ▸ (stepGrid S hn).odd_side
  rw [← hw]
  refine forall_congr' fun μ => ?_
  obtain ⟨h, rfl⟩ := hodd
  have hp : 0 < 2 * h + 1 := by omega
  have e1 : ((2 * h + 1 : ℕ) / 2 : ℕ) = h := by omega
  have e2 : (((2 * h + 1 : ℕ) : ℤ) - 1) / 2 = h := by push_cast; omega
  have k1 := le_arcIdx_iff hp (t := z μ) (u := ((c μ).val : ℤ))
  have k2 := arcIdx_le_iff hp (t := z μ) (u := ((c μ).val : ℤ) + 1)
  rw [e2] at k1 k2
  rw [e1]
  show ((2 * h + 1 : ℕ) : ℤ) * ((c μ).val : ℤ) - (h : ℕ) - (0 : ℕ) ≤ z μ ∧
    z μ ≤ ((2 * h + 1 : ℕ) : ℤ) * (((c μ).val : ℤ) + (2 : ℕ) - 1) + (h : ℕ) + (0 : ℕ) ↔ _
  have e3 : ((2 * h + 1 : ℕ) : ℤ) * (((c μ).val : ℤ) + 1 + 1) = ((2 * h + 1 : ℕ) : ℤ) * (((c μ).val : ℤ) + (2 : ℕ) - 1) +
      ((2 * h + 1 : ℕ) : ℤ) := by push_cast; ring
  rw [e3] at k2
  generalize ((2 * h + 1 : ℕ) : ℤ) * (((c μ).val : ℤ) + (2 : ℕ) - 1) = P₂ at k2 ⊢
  generalize ((2 * h + 1 : ℕ) : ℤ) * ((c μ).val : ℤ) = P₁ at k1 ⊢
  generalize arcIdx (2 * h + 1) (z μ) = t at k1 k2 ⊢
  generalize ((c μ).val : ℤ) = v at k1 k2 ⊢
  omega

theorem mem_octant {c d : (scaleGrid S n).Idx} : d ∈ octant c ↔ ∀ μ, d μ = c μ ∨ d μ = c μ + 1 := by
  unfold octant
  rw [Finset.mem_filter]
  exact ⟨fun h => h.2, fun h => ⟨Finset.mem_univ _, h⟩⟩

/-- An index near `c_μ` from an integer near its representative. -/
theorem intCast_idx (c : (scaleGrid S n).Idx) (μ : Fin 4) {m : ℤ} (h : m = ((c μ).val : ℤ) ∨ m = ((c μ).val : ℤ) + 1) :
    ((m : ℤ) : ZMod (scaleGrid S n).n) = c μ ∨ ((m : ℤ) : ZMod (scaleGrid S n).n) = c μ + 1 := by
  have e : ((((c μ).val : ℕ) : ℤ) : ZMod (scaleGrid S n).n) = c μ := by
    rw [Int.cast_natCast]; exact ZMod.natCast_zmod_val (c μ)
  rcases h with rfl | rfl
  · exact Or.inl e
  · right; rw [Int.cast_add, e, Int.cast_one]

/-- The representative of an index. -/
theorem idx_val_cast (c : (scaleGrid S n).Idx) (μ : Fin 4) : ((((c μ).val : ℕ) : ℤ) : ZMod (scaleCells S n)) = c μ := by
  rw [Int.cast_natCast]
  exact ZMod.natCast_zmod_val (c μ)

/-- The multiple `g m` of the side of the cubes, on the circle, for an integer representative `m` of an index. -/
theorem gridSide_mul_intCast (hn : n ≤ S.k) (m : ℤ) :
    ((gridSide S (S.L ^ S.mM) n * (m : ℝ) : ℝ) : AddCircle (ellT S.L S.mT)) =
      ((gridSide S (S.L ^ S.mM) n * (((m : ZMod (scaleCells S n)).val : ℕ) : ℝ) : ℝ) : AddCircle (ellT S.L S.mT)) := by
  have hper : gridSide S (S.L ^ S.mM) n * (scaleCells S n : ℝ) = ellT S.L S.mT := scaleGrid_period S hn
  have h1 : ((((m : ZMod (scaleCells S n)).val : ℕ) : ℤ) : ZMod (scaleCells S n)) = (m : ZMod (scaleCells S n)) := by simp
  obtain ⟨r, hr⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).1 h1
  have h2 : (m : ℝ) = (((m : ZMod (scaleCells S n)).val : ℕ) : ℝ) + (scaleCells S n : ℝ) * (r : ℝ) := by
    have : m = (((m : ZMod (scaleCells S n)).val : ℕ) : ℤ) + (scaleCells S n : ℤ) * r := by linarith only [hr]
    exact_mod_cast this
  have h3 : gridSide S (S.L ^ S.mM) n * (m : ℝ) =
      gridSide S (S.L ^ S.mM) n * (((m : ZMod (scaleCells S n)).val : ℕ) : ℝ) + r • ellT S.L S.mT := by
    rw [zsmul_eq_mul, ← hper]
    linear_combination (gridSide S (S.L ^ S.mM) n) * h2
  rw [h3, AddCircle.coe_add, AddCircle.coe_zsmul, AddCircle.coe_period, smul_zero, add_zero]

/-- **The box over an octant in `Y`** is a box of the condition (i) of the pair space at the scale `n`. -/
theorem octantBox_pairBox (hn : n ≤ S.k) {c : (scaleGrid S n).Idx} (h : gset S n (octant c) ⊆ Y) : PairBox S Y n (octantBox c) := by
  refine ⟨fun μ => ?_, fun z hz => h ?_⟩
  · show 2 ≤ 20 * S.L
    have := S.Lpos
    omega
  have hg : 0 < gridSide S (S.L ^ S.mM) n := gridSide_pos S S.mM n
  have hgw := gridSide_eq_boxWidth S n
  have key : ∀ μ, ∃ m : ℤ, ((c μ).val : ℤ) ≤ m ∧ m ≤ ((c μ).val : ℤ) + 1 ∧
      |z μ - gridSide S (S.L ^ S.mM) n * m| ≤ gridSide S (S.L ^ S.mM) n / 2 := fun μ => by
    obtain ⟨h1, h2⟩ := hz μ
    have e1 : ((octantBox c).firstCell μ : ℝ) = (((c μ).val : ℤ) : ℝ) := rfl
    have e2 : (((octantBox c).cells μ : ℕ) : ℝ) = 2 := by show ((2 : ℕ) : ℝ) = 2; norm_num
    rw [e1] at h1 h2
    rw [e2] at h2
    refine exists_row_index hg (by omega) ?_ ?_
    · rw [hgw]; refine le_trans (le_of_eq ?_) h1; push_cast; ring
    · rw [hgw]; refine h2.trans (le_of_eq ?_); push_cast; ring
  choose m h1 h2 h3 using key
  refine Set.mem_iUnion₂.2 ⟨fun μ => ((m μ : ℤ) : ZMod (scaleCells S n)), ?_, mem_cell.2 ((pi_norm_le_iff_of_nonneg (by positivity)).2
    fun μ => ?_)⟩
  · exact mem_octant.2 fun μ => intCast_idx c μ (by have := h1 μ; have := h2 μ; omega)
  · show ‖((z μ : ℝ) : AddCircle (ellT S.L S.mT)) -
      ((gridSide S (S.L ^ S.mM) n * (((m μ : ZMod (scaleCells S n)).val : ℕ) : ℝ) : ℝ) : AddCircle (ellT S.L S.mT))‖ ≤ _
    rw [← gridSide_mul_intCast hn, ← AddCircle.coe_sub]
    exact QuotientAddGroup.norm_mk_le_norm.trans (h3 μ)

/-- **The gauge of a box over an octant, on the torus** (`lem:space-bounds`). -/
theorem exists_gaugeOn_octant (hn : n < S.k) (c : (scaleGrid S n).Idx) {V : Config N (SequenceAverages.N0 S)}
    (hV : ∀ μ x, V μ x ∈ G.carrier) {K : ℝ} (hK0 : 0 ≤ K) (hK : K ≤ 1 / 64) (h : BoxGaugeG G S V n (octantBox c) K) :
    ∃ v A, GaugeOn G S (gset S n (octant c)) n K V v A := by
  obtain ⟨D, hD⟩ : ∃ D, D = (octantBox c).fineSites (boxWidth S n) 0 := ⟨_, rfl⟩
  have hred : ∀ z : Fin 4 → ℤ, reduceCover (SequenceAverages.N0 S) z = ofs 0 z := fun z => (zero_add _).symm
  obtain ⟨v, A, h1, h2, h3, h4, h5⟩ := h
  rw [← hD] at h1 h2 h3 h4 h5
  have hg : HasGaugeOn G (a0 S) V D (sp S.L S.k n) K := by
    refine ⟨fun z => if hz : z ∈ D then ⟨v z, h1 z hz⟩ else 1, A, fun μ z hz hz' => ⟨h2 μ z hz hz', ?_, h4 μ z hz hz'⟩,
      fun μ ν z k0 k1 k2 k3 => h5 μ ν z k0 k2 k1 k3⟩
    simp only [dite_eq_left hz, dite_eq_left hz']
    rw [mul_smul, ← hred]
    exact h3 μ z hz hz'
  obtain ⟨X, hX⟩ : ∃ X : Finset (Site (SequenceAverages.N0 S)), ∀ x, x ∈ X ↔ S.ef x ∈ gset S n (octant c) :=
    ⟨Finset.univ.filter fun x => S.ef x ∈ gset S n (octant c), fun x => by simp⟩
  -- the box covers the octant
  have hcov : ∀ x, x ∈ X ↔ ∃ z ∈ D, ofs 0 z = x := fun x => by
    rw [hX, ef_mem_gset_iff hn.le]
    have hmul := (stepGrid S hn.le).side_mul_num
    have hodd := (stepGrid S hn.le).odd_side
    constructor
    · intro hx
      have h0 : ∀ μ, ∃ z : ℤ, ((z : ℤ) : ZMod (SequenceAverages.N0 S)) = x μ ∧
          (arcIdx (stepGrid S hn.le).side z = ((c μ).val : ℤ) ∨ arcIdx (stepGrid S hn.le).side z = ((c μ).val : ℤ) + 1) := fun μ => by
        have e := idx_val_cast c μ
        rcases mem_octant.1 hx μ with h' | h'
        · obtain ⟨z, e1, e2⟩ := exists_lift_arcIdx hmul hodd (a := x μ) (P := ((c μ).val : ℤ)) (h'.trans e.symm)
          exact ⟨z, e1, Or.inl e2⟩
        · have e' : ((((c μ).val : ℤ) + 1 : ℤ) : ZMod (scaleGrid S n).n) = c μ + 1 :=
            (Int.cast_add _ _).trans (congrArg₂ (· + ·) e Int.cast_one)
          obtain ⟨z, e1, e2⟩ := exists_lift_arcIdx hmul hodd (a := x μ) (P := ((c μ).val : ℤ) + 1) (h'.trans e'.symm)
          exact ⟨z, e1, Or.inr e2⟩
      choose z e1 e2 using h0
      exact ⟨z, by rw [hD]; exact (mem_octantBox hn.le c z).2 e2, by rw [← hred]; exact funext e1⟩
    · rintro ⟨z, hz, rfl⟩
      rw [hD] at hz
      refine mem_octant.2 fun μ => ?_
      have e1 : (stepGrid S hn.le).cubeOf (ofs 0 z) μ = ((arcIdx (stepGrid S hn.le).side (z μ) : ℤ) : ZMod (scaleGrid S n).n) := by
        rw [← hred]; exact blockIdx_intCast hmul hodd (z μ)
      rw [e1]
      exact intCast_idx c μ ((mem_octantBox hn.le c z).1 hz μ)
  -- the covering map is injective on the box with its neighbours
  have hinj : Set.InjOn (reduceCover (SequenceAverages.N0 S)) ((octantBox c).fineSites (boxWidth S n) 1) := by
    refine (octantBox c).reduceCover_injOn _ _ _ fun μ => ?_
    show boxWidth S n * 2 + 2 * 1 < SequenceAverages.N0 S
    have e0 : (stepGrid S hn.le).side * (2 * S.L ^ (S.mT + S.k - (S.mM + n))) = SequenceAverages.N0 S := (stepGrid S hn.le).side_mul_num
    rw [boxWidth_eq_side hn.le]
    have h1 := (stepGrid S hn.le).odd_side.pos
    have h2 : S.L ≤ S.L ^ (S.mT + S.k - (S.mM + n)) := Nat.le_self_pow (by have := S.mM_le; omega) _
    have h3 : 3 ≤ S.L := S.three_le_L
    have h4 : (stepGrid S hn.le).side * 6 ≤ (stepGrid S hn.le).side * (2 * S.L ^ (S.mT + S.k - (S.mM + n))) :=
      Nat.mul_le_mul_left _ (by omega)
    rw [e0] at h4
    omega
  have hD1 : D ⊆ (octantBox c).fineSites (boxWidth S n) 1 := fun z hz μ => by
    rw [hD] at hz
    obtain ⟨a, b⟩ := hz μ
    push_cast at a b ⊢
    exact ⟨by linarith only [a], by linarith only [b]⟩
  have hD2 : ∀ z ∈ D, ∀ μ : Fin 4, z + Pi.single μ (1 : ℤ) ∈ (octantBox c).fineSites (boxWidth S n) 1 := fun z hz μ ν => by
    rw [hD] at hz
    obtain ⟨a, b⟩ := hz ν
    have e : (z + Pi.single μ (1 : ℤ) : Fin 4 → ℤ) ν = z ν + if ν = μ then 1 else 0 := by rw [Pi.add_apply, Pi.single_apply]
    rw [e]
    push_cast at a b ⊢
    split_ifs <;> exact ⟨by linarith only [a], by linarith only [b]⟩
  obtain ⟨v', hv'⟩ := hg.exists_torus hcov
    (fun z hz z' hz' μ he => hinj (hD1 hz') (hD2 z hz μ) (by rw [hred, hred]; exact he))
    (fun z hz z' hz' he => hinj (hD1 hz') (hD1 hz) (by rw [hred, hred]; exact he))
  obtain ⟨A₁, hb, hc⟩ := isSmallGaugeOn_iff.1 hv'
  refine ⟨fun x => v' x, fun μ x => if (μ, x) ∈ WilsonLoop.bondsIn X then A₁ μ x else 0, hV, fun x => (v' x).2, fun μ x => ?_,
    fun μ x hx => ?_, fun μ x hx => ?_, fun μ ν x hx => ?_, hK0, hK⟩
  · show (if (μ, x) ∈ WilsonLoop.bondsIn X then A₁ μ x else 0) ∈ G.lie
    split_ifs with hx
    · exact (hb _ hx).1
    · exact G.zero_mem_lie
  · have hx' : (μ, x) ∈ WilsonLoop.bondsIn X := mem_bondsIn.2 ⟨(hX _).2 hx.1, (hX _).2 hx.2⟩
    show V.gauge (fun x => (v' x : (Matrix (Fin N) (Fin N) ℂ)ˣ)) μ x =
      expU (Complex.I • (aC S • if (μ, x) ∈ WilsonLoop.bondsIn X then A₁ μ x else 0))
    rw [ite_eq_left hx', smul_smul]
    exact (hb _ hx').2.1
  · have hx' : (μ, x) ∈ WilsonLoop.bondsIn X := mem_bondsIn.2 ⟨(hX _).2 hx.1, (hX _).2 hx.2⟩
    show sp S.L S.k n * ‖if (μ, x) ∈ WilsonLoop.bondsIn X then A₁ μ x else 0‖ ≤ K
    rw [ite_eq_left hx']
    exact (hb _ hx').2.2
  · have p0 := (hX _).2 hx.1
    have p1 := (hX _).2 hx.2.1
    have p2 := (hX _).2 hx.2.2.1
    have p3 := (hX _).2 hx.2.2.2
    have b1 : (ν, x + unit _ μ) ∈ WilsonLoop.bondsIn X := mem_bondsIn.2 ⟨p1, p3⟩
    have b2 : (ν, x) ∈ WilsonLoop.bondsIn X := mem_bondsIn.2 ⟨p0, p2⟩
    show sp S.L S.k n ^ 2 * ‖(aC S)⁻¹ • ((if (ν, x + unit _ μ) ∈ WilsonLoop.bondsIn X then A₁ ν (x + unit _ μ) else 0) -
      (if (ν, x) ∈ WilsonLoop.bondsIn X then A₁ ν x else 0))‖ ≤ K
    rw [ite_eq_left b1, ite_eq_left b2]
    refine hc x μ ν fun y hy => ?_
    simp only [plaqCorners, Finset.mem_insert, Finset.mem_singleton] at hy
    rcases hy with rfl | rfl | rfl | rfl
    exacts [p0, p1, p2, p3]

/-! ### The terms in a union of cubes of the next grid -/

/-- **The set `X^{∼3}` lies in the union of the cubes of `π_n` which contain a cube of it.** -/
theorem FinerIdx.dom_subset_natural {hn : n ≤ S.k} (i : FinerIdx hn) : i.dom ⊆ gset S n i.natural := by
  refine Set.iUnion₂_subset fun c hc z hz => ?_
  have hj : (i.1 : ℕ) ≤ n := Nat.lt_succ_iff.1 i.1.2
  obtain ⟨t, ht⟩ : ∃ t, t = (stepGrid S hn).side / (FinerIdx.grid hn i.1).side := ⟨_, rfl⟩
  have hodd : Odd t := ht ▸ CubeGrid.odd_div_side (side_dvd i.1)
  have hg : gridSide S (S.L ^ S.mM) n = gridSide S (S.L ^ S.mM) i.1 * t := by
    rw [ht, side_div]
    unfold gridSide sp
    have e : (S.L : ℝ) ^ n = (S.L : ℝ) ^ (i.1 : ℕ) * (S.L : ℝ) ^ (n - i.1) := by rw [← pow_add, Nat.add_sub_cancel' hj]
    rw [e]
    push_cast
    ring
  have hg0 : 0 < gridSide S (S.L ^ S.mM) i.1 := gridSide_pos S S.mM i.1
  refine Set.mem_iUnion₂.2 ⟨CubeGrid.parent (FinerIdx.grid hn i.1) (stepGrid S hn) c, CubeGrid.mem_cover.2 ⟨c, hc, rfl⟩,
    mem_cell.2 ((pi_norm_le_iff_of_nonneg (by rw [hg]; positivity)).2 fun μ => ?_)⟩
  have h1 : ‖z μ - ((gridSide S (S.L ^ S.mM) i.1 * (((c μ).val : ℕ) : ℝ) : ℝ) : AddCircle (ellT S.L S.mT))‖ ≤
      gridSide S (S.L ^ S.mM) i.1 / 2 := (norm_le_pi_norm (z - gctr S i.1 c) μ).trans (mem_cell.1 hz)
  have h2 := abs_sub_mul_arcIdx_le hodd ((c μ).val : ℤ)
  obtain ⟨P, hP⟩ : ∃ P, P = arcIdx t ((c μ).val : ℤ) := ⟨_, rfl⟩
  have e1 : CubeGrid.parent (FinerIdx.grid hn i.1) (stepGrid S hn) c μ = ((P : ℤ) : ZMod (scaleCells S n)) := by
    have e2 : ((((c μ).val : ℕ) : ℤ) : ZMod (FinerIdx.grid hn i.1).num) = c μ := by
      rw [Int.cast_natCast]; exact ZMod.natCast_zmod_val (c μ)
    have e3 := blockIdx_intCast (CubeGrid.div_side_mul_num (side_dvd (hn := hn) i.1)) (ht ▸ hodd) (((c μ).val : ℕ) : ℤ)
    rw [e2] at e3
    rw [hP, ht]
    exact e3
  show ‖z μ - ((gridSide S (S.L ^ S.mM) n *
    (((CubeGrid.parent (FinerIdx.grid hn i.1) (stepGrid S hn) c μ).val : ℕ) : ℝ) : ℝ) : AddCircle (ellT S.L S.mT))‖ ≤ _
  rw [e1]
  show ‖z μ - ((gridSide S (S.L ^ S.mM) n * ((((P : ℤ) : ZMod (scaleCells S n)).val : ℕ) : ℝ) : ℝ) : AddCircle (ellT S.L S.mT))‖ ≤ _
  rw [← gridSide_mul_intCast hn]
  rw [← hP] at h2
  have h3 : ‖((gridSide S (S.L ^ S.mM) i.1 * (((c μ).val : ℕ) : ℝ) - gridSide S (S.L ^ S.mM) n * (P : ℝ) : ℝ) :
      AddCircle (ellT S.L S.mT))‖ ≤ gridSide S (S.L ^ S.mM) i.1 * (((t : ℝ) - 1) / 2) := by
    refine QuotientAddGroup.norm_mk_le_norm.trans ?_
    have e : gridSide S (S.L ^ S.mM) i.1 * (((c μ).val : ℕ) : ℝ) - gridSide S (S.L ^ S.mM) n * (P : ℝ) =
        gridSide S (S.L ^ S.mM) i.1 * ((((c μ).val : ℕ) : ℝ) - t * P) := by rw [hg]; ring
    rw [e, Real.norm_eq_abs, abs_mul, abs_of_pos hg0]
    refine mul_le_mul_of_nonneg_left ?_ hg0.le
    have h4 : 2 * |((c μ).val : ℤ) - t * P| ≤ (t : ℤ) - 1 := by
      have := Int.ediv_mul_le ((t : ℤ) - 1) (two_ne_zero)
      linarith only [this, h2]
    have h5 : (2 : ℝ) * |(((c μ).val : ℕ) : ℝ) - t * P| ≤ (t : ℝ) - 1 := by exact_mod_cast h4
    linarith only [h5]
  have e4 : z μ - ((gridSide S (S.L ^ S.mM) n * (P : ℝ) : ℝ) : AddCircle (ellT S.L S.mT)) =
      (z μ - ((gridSide S (S.L ^ S.mM) i.1 * (((c μ).val : ℕ) : ℝ) : ℝ) : AddCircle (ellT S.L S.mT))) +
        ((gridSide S (S.L ^ S.mM) i.1 * (((c μ).val : ℕ) : ℝ) - gridSide S (S.L ^ S.mM) n * (P : ℝ) : ℝ) :
          AddCircle (ellT S.L S.mT)) := by
    rw [AddCircle.coe_sub]; abel
  rw [e4]
  refine (norm_add_le _ _).trans ((add_le_add h1 h3).trans (le_of_eq ?_))
  rw [hg]; ring

/-- An octant which meets `X^{∼3}` lies in `X'` if `X̂^{∼3} ⊂ X'`, for a term of a finer scale. -/
theorem octant_subset_coarse {hj : n + 1 ≤ S.k} (i : FinerIdx (Nat.le_of_succ_le hj)) (hi : (i.1 : ℕ) < n)
    {X' : Finset (scaleGrid S (n + 1)).Idx} (hX : coarseSet S hj i.hat ⊆ X') {c : (scaleGrid S n).Idx}
    (hc : ∃ x ∈ RetainedSmallField.fineSet S i.dom, (stepGrid S (Nat.le_of_succ_le hj)).cubeOf x ∈ octant c) :
    gset S n (octant c) ⊆ gset S (n + 1) X' := by
  obtain ⟨x, hx, hxc⟩ := hc
  have h3 : 3 ≤ (stepGrid S (Nat.le_of_succ_le hj)).side / (FinerIdx.grid (Nat.le_of_succ_le hj) i.1).side := by
    rw [side_div]
    exact S.three_le_L.trans (Nat.le_self_pow (by omega) _)
  have h1 : (stepGrid S (Nat.le_of_succ_le hj)).cubeOf x ∈ Cubes.enlarge i.hat :=
    CubeGrid.mem_unionSites.1 (CubeGrid.unionSites_enlargeIter_subset_enlarge_cover (side_dvd i.1) h3 i.2
      (CubeGrid.mem_unionSites.2 (i.mem_dom_iff.1 hx)))
  have h2 : octant c ⊆ Cubes.enlargeIter 3 i.hat := fun d hd => by
    have hd' := mem_octant.1 hd
    have hxc' := mem_octant.1 hxc
    have ht : Cubes.Touch ((stepGrid S (Nat.le_of_succ_le hj)).cubeOf x) d := by
      refine Cubes.touch_iff_grid_touch.2 fun ν => ?_
      rcases hd' ν with a | a <;> rcases hxc' ν with b | b <;> rw [a, b]
      · right; left; exact sub_self _
      · left; exact sub_add_cancel_left _ _
      · right; right; exact add_sub_cancel_left _ _
      · right; left; exact sub_self _
    have h4 : d ∈ Cubes.enlargeIter 2 i.hat := by
      rw [Cubes.enlargeIter_succ, Cubes.enlargeIter_succ]
      exact Cubes.mem_enlarge.2 ⟨_, h1, ht⟩
    exact Cubes.enlargeIter_mono_left (by norm_num) _ h4
  exact ((gset_subset_iff (Nat.le_of_succ_le hj)).2 h2).trans ((gset_enlarge_subset hj _).trans ((gset_subset_iff hj).2 hX))

/-- **`lem:space-bounds`, for the terms of `prop:r-potentials-pairs`.** A pair with the conditions (i)–(iii) of the pair space at the scale
`n + 1` on the union `Y` of the cubes of `X'` satisfies the hypothesis (b) for the terms with `X̂^{∼3} ⊂ X'`: the numbers of the forms are at
most `max(α₁/L, γ₀/L²)` in the unit `a_n`, and the real part has on every octant which meets the set of a term of a finer scale a gauge
with the bound `6MB_rα₀/L`. The core has `2MB_rα₀/L`: here the box of cubes of `π_n` is first replaced by the box of the cubes of
`π_{n+1}` which contain its cubes, whose side is estimated by three times that of the box (`restriction_finer`). -/
theorem PairConditions.exists_spaceNumbers (hj : n + 1 ≤ S.k) {X' : Finset (scaleGrid S (n + 1)).Idx}
    {q : RetainedSmallField.PairOn (N := N) S (gset S (n + 1) X')}
    {U : SupportedConfig S (RetainedSmallField.fineSet S (gset S (n + 1) X')) N}
    {A' : XBonds S (gset S (n + 1) X') → Matrix (Fin N) (Fin N) ℂ} (h : PairConditions Q (n + 1) (gset S (n + 1) X') α₀ α₁ γ₀ q U A')
    (hα₀ : 0 ≤ α₀) (hN : 2 * (S.L ^ n + 2) < SequenceAverages.N0 S) {r : ℝ} (hr : G.IsLogRadius r)
    (h64 : 6 * (S.L : ℝ) ^ S.mM * Q.Br * α₀ / S.L ≤ 1 / 64) (hexp : Real.exp (6 * (S.L : ℝ) ^ S.mM * Q.Br * α₀ / S.L) - 1 ≤ r) :
    ∃ P : BaseForms N S,
      (∀ μ, ∀ x ∈ bondsOf (RetainedSmallField.fineSet S (gset S (n + 1) X')) μ,
        pairConfig S q μ x = P.cfg (supportedConfigValue S (RetainedSmallField.fineSet S (gset S (n + 1) X')) U) μ x) ∧
      (∀ μ x, IsInteriorBond S (RetainedSmallField.fineSet S (gset S (n + 1) X')) μ x →
        formValue S (gset S (n + 1) X') q.2 μ x =
          P.second (supportedConfigValue S (RetainedSmallField.fineSet S (gset S (n + 1) X')) U) μ x) ∧
      ∀ i : FinerIdx (Nat.le_of_succ_le hj), coarseSet S hj i.hat ⊆ X' →
        BaseNums G S i.dom n Q.βd (max (α₁ / S.L) (γ₀ / S.L ^ 2))
          (supportedConfigValue S (RetainedSmallField.fineSet S (gset S (n + 1) X')) U) P ∧
        ((i.1 : ℕ) < n → ∀ c : (stepGrid S (Nat.le_of_succ_le hj)).Idx,
          (∃ x ∈ RetainedSmallField.fineSet S i.dom, (stepGrid S (Nat.le_of_succ_le hj)).cubeOf x ∈ octant c) →
            ∃ v A, GaugeOn G S (gset S n (octant c)) n (6 * (S.L : ℝ) ^ S.mM * Q.Br * α₀ / S.L)
              (supportedConfigValue S (RetainedSmallField.fineSet S (gset S (n + 1) X')) U) v A) := by
  have hL : (0 : ℝ) < S.L := by exact_mod_cast S.Lpos
  have hsn := Lattices.sp_pos (k := S.k) S.Lpos n
  have hrat : sp S.L S.k n / sp S.L S.k (n + 1) = (S.L : ℝ)⁻¹ := by
    have h1 := Lattices.sp_pos (k := S.k) S.Lpos (n + 1)
    rw [div_eq_iff h1.ne']
    unfold sp
    rw [pow_succ]
    field_simp
  have h1 := restriction_finer S (Subset.refl (gset S (n + 1) X')) (Nat.lt_succ_self n) hj (isCubeUnion_gset hj X') hα₀ h
  rw [restrictPairTo_self, restrictRealTo_self, restrictFormTo_self, hrat] at h1
  obtain ⟨P, hc, hs, hnum⟩ := PairConditions.exists_baseForms h1 hN
  have e1 : (S.L : ℝ)⁻¹ * α₁ = α₁ / S.L := by rw [div_eq_mul_inv, mul_comm]
  have e2 : (S.L : ℝ)⁻¹ ^ 2 * γ₀ = γ₀ / S.L ^ 2 := by rw [div_eq_mul_inv, mul_comm, inv_pow]
  rw [e1, e2] at hnum
  have hV : ∀ μ x, supportedConfigValue S (RetainedSmallField.fineSet S (gset S (n + 1) X')) U μ x ∈ G.carrier := fun μ x => by
    by_cases hx : (μ, x) ∈ supportBondSet S (RetainedSmallField.fineSet S (gset S (n + 1) X'))
    · rw [configValue_on S U hx]; exact h.real_mem _
    · have e : supportedConfigValue S (RetainedSmallField.fineSet S (gset S (n + 1) X')) U μ x = 1 := dite_eq_right hx
      rw [e]; exact G.carrier.one_mem
  refine ⟨P, hc, hs, fun i hi => ⟨hnum _ fun z hz => ?_, fun hin c hx => ?_⟩⟩
  · exact (gset_subset_iff hj).2 hi (gset_enlarge_subset hj _
      ((gset_subset_iff (Nat.le_of_succ_le hj)).2 (cover_enlargeIter_subset (side_dvd i.1) 3 i.2) (i.dom_subset_natural hz)))
  · have hbox := h1.real_boxes _ (octantBox_pairBox (Nat.le_of_succ_le hj) (octant_subset_coarse i hin hi hx))
    have eK : boxSide S n (octantBox (S := S) (n := n) c) / sp S.L S.k n * Q.Br * (3 * (S.L : ℝ)⁻¹ * α₀) =
        6 * (S.L : ℝ) ^ S.mM * Q.Br * α₀ / S.L := by
      have e3 : boxSide S n (octantBox (S := S) (n := n) c) = 2 * ((S.L : ℝ) ^ S.mM * sp S.L S.k n) := by
        unfold boxSide gridSide octantBox
        rw [Finset.sup_const Finset.univ_nonempty]
        push_cast
        ring
      rw [e3]
      field_simp
      ring
    rw [eK] at hbox
    have hBr : 0 ≤ Q.Br := zero_le_one.trans Q.one_le_Br
    have hK0 : 0 ≤ 6 * (S.L : ℝ) ^ S.mM * Q.Br * α₀ / S.L := by positivity
    refine exists_gaugeOn_octant hj c hV hK0 h64 (WalkFamilies.StepGeometry.boxGaugeG_of_boxGauge hr hV ?_ hbox)
    refine (sub_le_sub_right (Real.exp_le_exp.2 ?_) 1).trans hexp
    have ha : a0 S ≤ sp S.L S.k n := by
      have e0 : a0 S = sp S.L S.k 0 := by unfold sp; rw [pow_zero, one_mul]
      rw [e0]
      unfold sp
      have h2 : (S.L : ℝ) ^ 0 ≤ (S.L : ℝ) ^ n := pow_le_pow_right₀ (by exact_mod_cast S.Lpos) (Nat.zero_le n)
      exact mul_le_mul_of_nonneg_right h2 (eta_pos S.Lpos).le
    rw [mul_div_assoc', mul_comm, mul_div_assoc]
    exact mul_le_of_le_one_right hK0 ((div_le_one hsn).2 ha)

end CoreLean.WilsonLoop

end
