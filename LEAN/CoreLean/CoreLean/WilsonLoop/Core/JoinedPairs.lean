module

public import CoreLean.WilsonLoop.Core.Formations
public import CoreLean.WilsonLoop.Core.RealForms

@[expose] public section

/-!
# Pairs which are joined to real pairs within a class

Core (`BALABAN_CORE.tex`), `def:other-terms` ("Continuation along a formation") and `def:evaluation-pairs`: the conditions on a complex pair are imposed on the
whole family which joins it to real pairs. The family is holomorphic at the segment from `-i` to `i`, it is real at the real parameters near zero, the pair is
its value at `i`, and the conditions of the class hold on the closed segment. There a field is replaced by an average of itself and its adjoint, so that the
bounds on it are preserved, also at equality. The family carries the forms `A'`, `K`, `ψ`, `p` of the explicit conditions, which the estimates of the moves read
as holomorphic functions of the parameter.

* `JoinedToReal`: the definition; `JoinedToReal.of_real`: the real pairs of the class; `JoinedToReal.restrict`: restrictions.
* `matLine_D0`, `matLine_Ds2`: the Hermitian parts of the covariant derivatives.
* `IsMoveField.segment`: the bounds of the fields of a move on the segment.
* `BaseForms.move`, `JoinedToReal.move`: the forms of a moved pair, and the moved pairs.
* `JoinedToReal.move_explicit`: the moved pairs over a pair of a class with the explicit conditions.
* `formedSet`, `JoinedToReal.move_formedSet`: the sets `𝔈_j(X; θρ)`, `𝔈_j(X; ρ)` with the forms, and `lem:step-pairs`(i) for joined pairs.
-/

open Set Filter
open scoped Matrix Matrix.Norms.L2Operator Topology

noncomputable section

namespace CoreLean.WilsonLoop

open Lattices SeqDom SequenceAverages SequenceIndex SequenceOperators RetainedGauge RetainedVariational PairConcrete LatticePaths
  SpaceStability MovedPlaquette RetainedSmallField MultiscaleAverages WalkLocal RetainedUnit WalkFamilies

variable {N : ℕ} [NeZero N] {S : SeqDom} {G : GaugeGroup N} {hG : G.LieInput}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "Fine" => Site (SequenceAverages.N0 S)

/-- The forms are holomorphic at `z` where the explicit conditions on `X` read them. -/
structure FormsAnalyticAt (X : Set (Tor (ellT S.L S.mT))) (F : ℂ → BaseForms N S) (z : ℂ) : Prop where
  A : ∀ μ, ∀ x ∈ bondsOf (fineSet S X) μ, AnalyticAt ℂ (fun z => (F z).A μ x) z
  K : ∀ μ ν x, μ ≠ ν → PlaqIn (fineSet S X) μ ν x → AnalyticAt ℂ (fun z => (F z).K μ ν x) z
  ψ : ∀ x ∈ fineSet S X, AnalyticAt ℂ (fun z => (F z).ψ x) z
  p : ∀ μ x, IsInteriorBond S (fineSet S X) μ x → AnalyticAt ℂ (fun z => (F z).p μ x) z
  base : ∀ μ, ∀ x ∈ bondsOf (fineSet S X) μ, AnalyticAt ℂ (fun z => (F z).base μ x) z

/-- The forms are real where the explicit conditions on `X` read them. -/
structure FormsReal (G : GaugeGroup N) (X : Set (Tor (ellT S.L S.mT))) (F : BaseForms N S) : Prop where
  A : ∀ μ, ∀ x ∈ bondsOf (fineSet S X) μ, F.A μ x ∈ G.lie
  K : ∀ μ ν x, μ ≠ ν → PlaqIn (fineSet S X) μ ν x → F.K μ ν x ∈ G.lie
  ψ : ∀ x ∈ fineSet S X, F.ψ x ∈ G.lie
  p : ∀ μ x, IsInteriorBond S (fineSet S X) μ x → F.p μ x ∈ G.lie
  base : ∀ μ, ∀ x ∈ bondsOf (fineSet S X) μ, F.base μ x ∈ G.lie

/-- A pair is real. -/
def PairData.IsReal (G : GaugeGroup N) (P : PairData S N) : Prop := ∀ μ x, P.Ub μ x ∈ G.carrier ∧ P.J μ x ∈ G.lie

/-- **The pair `p.1` with the forms `p.2` is joined to real pairs within the class `𝔓`** by a family of pairs with its label and its gauge field. -/
def JoinedToReal (G : GaugeGroup N) (𝔓 : Set (PairData S N × BaseForms N S)) (p : PairData S N × BaseForms N S) : Prop :=
  ∃ (Pz : ℂ → PairData S N) (Fz : ℂ → BaseForms N S), Pz Complex.I = p.1 ∧ Fz Complex.I = p.2 ∧
    (∀ z, (Pz z).j = p.1.j ∧ (Pz z).Ω = p.1.Ω ∧ (Pz z).X = p.1.X ∧ (Pz z).U = p.1.U) ∧
    (∀ y ∈ Icc (-1 : ℝ) 1, (∀ μ x, AnalyticAt ℂ (fun z => ((Pz z).Ub μ x : Matrix (Fin N) (Fin N) ℂ)) (y * Complex.I)) ∧
      (∀ μ x, AnalyticAt ℂ (fun z => (Pz z).J μ x) (y * Complex.I)) ∧ FormsAnalyticAt p.1.X Fz (y * Complex.I)) ∧
    (∀ᶠ r : ℝ in 𝓝 0, (Pz r).IsReal G ∧ FormsReal G p.1.X (Fz r)) ∧
    ∀ y ∈ Icc (-1 : ℝ) 1, (Pz (y * Complex.I), Fz (y * Complex.I)) ∈ 𝔓

/-- A real pair of the class with real forms, with the constant family. -/
theorem JoinedToReal.of_real {𝔓 : Set (PairData S N × BaseForms N S)} {p : PairData S N × BaseForms N S} (h : p ∈ 𝔓) (hr : p.1.IsReal G)
    (hF : FormsReal G p.1.X p.2) : JoinedToReal G 𝔓 p :=
  ⟨fun _ => p.1, fun _ => p.2, rfl, rfl, fun _ => ⟨rfl, rfl, rfl, rfl⟩, fun _ _ => ⟨fun _ _ => analyticAt_const, fun _ _ => analyticAt_const,
    ⟨fun _ _ _ => analyticAt_const, fun _ _ _ _ _ => analyticAt_const, fun _ _ => analyticAt_const, fun _ _ _ => analyticAt_const, fun _ _ _ => analyticAt_const⟩⟩,
    Filter.Eventually.of_forall fun _ => ⟨hr, hF⟩, fun _ _ => h⟩

/-- A joined pair belongs to the class. -/
theorem JoinedToReal.mem {𝔓 : Set (PairData S N × BaseForms N S)} {p : PairData S N × BaseForms N S} (h : JoinedToReal G 𝔓 p) : p ∈ 𝔓 := by
  obtain ⟨Pz, Fz, h1, h2, -, -, -, h3⟩ := h
  have h4 := h3 1 ⟨by norm_num, le_rfl⟩
  rwa [Complex.ofReal_one, one_mul, h1, h2] at h4

/-- The restrictions of a joined pair, with the same forms. -/
theorem JoinedToReal.restrict {𝔓 𝔓' : Set (PairData S N × BaseForms N S)} {p : PairData S N × BaseForms N S} (h : JoinedToReal G 𝔓 p) {j : ℕ}
    {Ω : ℕ → Set (Tor (ellT S.L S.mT))} {X : Set (Tor (ellT S.L S.mT))} (hX : X ⊆ p.1.X)
    (hm : ∀ p' ∈ 𝔓, p'.1.j = p.1.j → p'.1.Ω = p.1.Ω → p'.1.X = p.1.X → p'.1.U = p.1.U → (p'.1.restrict j Ω X, p'.2) ∈ 𝔓') :
    JoinedToReal G 𝔓' (p.1.restrict j Ω X, p.2) := by
  obtain ⟨Pz, Fz, hP, hF, h1, h2, h3, h4⟩ := h
  have hs : fineSet S X ⊆ fineSet S p.1.X := preimage_mono hX
  refine ⟨fun z => (Pz z).restrict j Ω X, Fz, congrArg (fun P => P.restrict j Ω X) hP, hF, fun z => ⟨rfl, rfl, rfl, (h1 z).2.2.2⟩, fun y hy => ?_, ?_,
    fun y hy => ?_⟩
  · obtain ⟨a1, a2, a3⟩ := h2 y hy
    exact ⟨a1, a2, ⟨fun μ x hx => a3.A μ x ⟨hs hx.1, hs hx.2⟩, fun μ ν x hne hx => a3.K μ ν x hne (plaqIn_mono S hs hx), fun x hx => a3.ψ x (hs hx),
      fun μ x hx => a3.p μ x (isInteriorBond_mono hs hx), fun μ x hx => a3.base μ x ⟨hs hx.1, hs hx.2⟩⟩⟩
  · filter_upwards [h3] with r hr
    exact ⟨hr.1, ⟨fun μ x hx => hr.2.A μ x ⟨hs hx.1, hs hx.2⟩, fun μ ν x hne hx => hr.2.K μ ν x hne (plaqIn_mono S hs hx), fun x hx => hr.2.ψ x (hs hx),
      fun μ x hx => hr.2.p μ x (isInteriorBond_mono hs hx), fun μ x hx => hr.2.base μ x ⟨hs hx.1, hs hx.2⟩⟩⟩
  · obtain ⟨e1, e2, e3, e4⟩ := h1 (y * Complex.I)
    exact hm _ (h4 y hy) e1 e2 e3 e4

/-! ### The Hermitian part -/

omit [NeZero N] in
theorem matLine_add (M M' : Mat) (z : ℂ) : matLine (M + M') z = matLine M z + matLine M' z := by
  have h := matLine_sub M (-M') z
  rwa [matLine_neg, sub_neg_eq_add, sub_neg_eq_add] at h

omit [NeZero N] in
theorem norm_matLine_zero_le (M : Mat) : ‖matLine M 0‖ ≤ ‖M‖ := by
  have h0 : ‖Mᴴ‖ = ‖M‖ := Matrix.l2_opNorm_conjTranspose M
  rw [matLine, zero_smul, add_zero, norm_smul, show ‖(1 / 2 : ℂ)‖ = 1 / 2 by norm_num]
  have := norm_add_le M Mᴴ
  linarith only [this, h0]

section Derivatives

variable {U : Config N (SequenceAverages.N0 S)}

theorem matLine_D0 (hU : ∀ μ x, U μ x ∈ G.carrier) (ψ : Form0 N (SequenceAverages.N0 S)) (z : ℂ) (μ : Fin 4) (x : Site (SequenceAverages.N0 S)) :
    D0 (aC S) U (fun y => matLine (ψ y) z) μ x = matLine (D0 (aC S) U ψ μ x) z := by
  show (aC S)⁻¹ • (Ad (U μ x) (matLine (ψ (x + unit _ μ)) z) - matLine (ψ x) z) =
    matLine ((aC S)⁻¹ • (Ad (U μ x) (ψ (x + unit _ μ)) - ψ x)) z
  have ec : (aC S)⁻¹ = (((a0 S)⁻¹ : ℝ) : ℂ) := (Complex.ofReal_inv _).symm
  rw [ec, matLine_realSmul, matLine_sub, matLine_Ad (hU μ x)]

theorem matLine_Ds2 (hU : ∀ μ x, U μ x ∈ G.carrier) (K : Form2 N (SequenceAverages.N0 S)) (z : ℂ) (μ : Fin 4) (x : Site (SequenceAverages.N0 S)) :
    Ds2 (aC S) U (fun μ ν y => matLine (K μ ν y) z) μ x = matLine (Ds2 (aC S) U K μ x) z := by
  have ec : (aC S)⁻¹ = (((a0 S)⁻¹ : ℝ) : ℂ) := (Complex.ofReal_inv _).symm
  have h0 : matLine (0 : Mat) z = 0 := by simpa only [sub_self] using matLine_sub (0 : Mat) 0 z
  have key : ∀ s : Finset (Fin 4), (∑ ν ∈ s, if ν ≠ μ then Dbw (aC S) U ν (fun y => matLine (K ν μ y) z) x else 0) =
      matLine (∑ ν ∈ s, if ν ≠ μ then Dbw (aC S) U ν (K ν μ) x else 0) z := fun s => by
    induction s using Finset.induction_on with
    | empty => rw [Finset.sum_empty, Finset.sum_empty, h0]
    | insert ν s hν ih =>
      rw [Finset.sum_insert hν, Finset.sum_insert hν, matLine_add, ih]
      congr 1
      split_ifs
      · show (aC S)⁻¹ • (Ad (U.val ⟨x, ν, false⟩) (matLine (K ν μ (x - unit _ ν)) z) - matLine (K ν μ x) z) =
          matLine ((aC S)⁻¹ • (Ad (U.val ⟨x, ν, false⟩) (K ν μ (x - unit _ ν)) - K ν μ x)) z
        rw [ec, matLine_realSmul, matLine_sub, matLine_Ad (val_mem_G G hU _)]
      · exact h0.symm
  exact key _

end Derivatives

/-! ### The fields on the segment -/

omit [NeZero N] in
/-- On the segment the line of a matrix is an average of the matrix and its adjoint. -/
theorem norm_matLine_segment (M : Mat) {y : ℝ} (hy : y ∈ Icc (-1 : ℝ) 1) : ‖matLine M (y * Complex.I)‖ ≤ ‖M‖ := by
  have e : matLine M (y * Complex.I) = (((1 + y) / 2 : ℝ) : ℂ) • M + (((1 - y) / 2 : ℝ) : ℂ) • Mᴴ := by
    have h1 : ((y : ℂ) * Complex.I) * (-Complex.I / 2) = (y : ℂ) / 2 := by linear_combination (-(y : ℂ) / 2) * Complex.I_mul_I
    rw [matLine, smul_smul, h1, smul_add, smul_sub]
    push_cast
    module
  have h0 : ‖Mᴴ‖ = ‖M‖ := Matrix.l2_opNorm_conjTranspose M
  have h1 : 0 ≤ (1 + y) / 2 := by linarith only [hy.1]
  have h2 : 0 ≤ (1 - y) / 2 := by linarith only [hy.2]
  rw [e]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, norm_smul, Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg h1, Real.norm_of_nonneg h2, h0]
  exact le_of_eq (by ring)

/-- **The bounds of the fields of a move hold on the segment.** -/
theorem IsMoveField.segment {Q : PairSetting hG S} {n : ℕ} {X : Set (Tor (ellT S.L S.mT))} {U : Config N (SequenceAverages.N0 S)} {b : ℝ}
    {A : Form1 N (SequenceAverages.N0 S)} {ψ' : Form0 N (SequenceAverages.N0 S)} (hU : ∀ μ x, U μ x ∈ G.carrier) (h : IsMoveField Q n X U b A ψ') {y : ℝ}
    (hy : y ∈ Icc (-1 : ℝ) 1) : IsMoveField Q n X U b (fun μ x => matLine (A μ x) (y * Complex.I)) fun x => matLine (ψ' x) (y * Complex.I) := by
  have hs := Lattices.sp_pos (k := S.k) S.Lpos n
  have hhol : ∀ γ : List (Bond (SequenceAverages.N0 S)), U.hol γ ∈ G.carrier := fun γ => hol_mem_G G fun t _ => val_mem_G G hU t
  have hgo : ∀ {i : ℕ} {a c : ℝ}, a ≤ c → sp S.L S.k n ^ i * c ≤ b → sp S.L S.k n ^ i * a ≤ b := fun hac hc =>
    (mul_le_mul_of_nonneg_left hac (pow_pos hs _).le).trans hc
  have hg : ∀ q x, Transports.gradU (aC S) U (fun μ x => matLine (A μ x) (y * Complex.I)) q x = matLine (Transports.gradU (aC S) U A q x) (y * Complex.I) :=
    fun q x => matLine_D0 hU (A q.2) _ q.1 x
  refine ⟨fun μ x => matLine_mem hG (h.form_mem μ x) _, fun x => matLine_mem hG (h.fun_mem x) _,
    ⟨(mul_le_mul_of_nonneg_left ?_ hs.le).trans h.form.sup, hgo ?_ h.form.grad, hgo ?_ h.form.holder⟩, hgo ?_ h.fun_sup, hgo ?_ h.fun_holder⟩
  · exact (supOn_le_iff (supOn_nonneg fun _ => norm_nonneg _)).2 fun q hq => (norm_matLine_segment _ hy).trans
      (le_supOn (P := fun q : Fin 4 × Fine => q.2 ∈ bondsOf (fineSet S X) q.1) (f := fun q => ‖A q.1 q.2‖) hq)
  · refine (supOn_le_iff (supOn_nonneg fun _ => norm_nonneg _)).2 fun q hq => ?_
    rw [hg]
    exact (norm_matLine_segment _ hy).trans (le_supOn (P := fun q : Fin 4 × Fin 4 × Fine => PlaqIn (fineSet S X) q.1 q.2.1 q.2.2)
      (f := fun q => ‖Transports.gradU (aC S) U A (q.1, q.2.1) q.2.2‖) hq)
  · refine (holderNormOn_le_iff holderNormOn_nonneg).2 fun q x x' Γ hb hx hd hs' => ?_
    refine le_trans (mul_le_mul_of_nonneg_left ?_ (by positivity)) ((holderNormOn_le_iff (L := S.L) (j := n) (U := U) (β := Q.βd)
      (f := Transports.gradU (aC S) U A) (P := fun q x x' => pairBox S (squareOffsets q.1 q.2) (squareOffsets_nonempty _ _) x x' ⊆ X)
        holderNormOn_nonneg).1 le_rfl q x x' Γ hb hx hd hs')
    rw [hg, hg, ← matLine_Ad (hhol Γ), ← matLine_sub]
    exact norm_matLine_segment _ hy
  · exact (supOn_le_iff (supOn_nonneg fun _ => norm_nonneg _)).2 fun x hx => (norm_matLine_segment _ hy).trans
      (le_supOn (P := fun x : Fine => x ∈ fineSet S X) (f := fun x => ‖ψ' x‖) hx)
  · refine (holderNormOn_le_iff holderNormOn_nonneg).2 fun q x x' Γ hb hx hd hs' => ?_
    refine le_trans (mul_le_mul_of_nonneg_left ?_ (by positivity)) ((holderNormOn_le_iff (L := S.L) (j := n) (U := U) (β := Q.βd)
      (f := fun _ : Unit => ψ') (P := fun _ x x' => pairBox S siteOffsets siteOffsets_nonempty x x' ⊆ X) holderNormOn_nonneg).1 le_rfl q x x' Γ hb hx hd hs')
    rw [← matLine_Ad (hhol Γ), ← matLine_sub]
    exact norm_matLine_segment _ hy

/-! ### Moved pairs -/

/-- The moved pair over a real pair with a real field and a real function is real. -/
theorem move_real {P : PairData S N} (hP : ∀ μ x, P.Ub μ x ∈ G.carrier ∧ P.J μ x ∈ G.lie) {A : Form1 N (SequenceAverages.N0 S)}
    {ψ' : Form0 N (SequenceAverages.N0 S)} (hA : ∀ μ x, A μ x ∈ G.lie) (hψ : ∀ x, ψ' x ∈ G.lie) (j : ℕ) (Ω : ℕ → Set (Tor (ellT S.L S.mT)))
    (X : Set (Tor (ellT S.L S.mT))) (μ : Fin 4) (x : Fine) :
    (P.move hG j Ω X A ψ').Ub μ x ∈ G.carrier ∧ (P.move hG j Ω X A ψ').J μ x ∈ G.lie := by
  have h1 := expMul_mem_carrier (a0 S) hA fun μ x => (hP μ x).1
  have e : (P.move hG j Ω X A ψ').Ub μ x = expMul (aC S) A P.Ub μ x := by
    show expU (Complex.I • (((a0 S : ℝ) : ℂ) • A μ x)) * P.Ub μ x = expU ((Complex.I * aC S) • A μ x) * P.Ub μ x
    rw [mul_smul]
  refine ⟨by rw [e]; exact h1 μ x, ?_⟩
  show movedSecond S hG P.Ub P.J A ψ' μ x ∈ G.lie
  rw [movedSecond_eq, sub_eq_add_neg]
  refine hG.add_mem _ (hG.add_mem _ (hP μ x).2 _ ?_) _ (hG.add_mem _ (current_mem_lie hG (a0 S) h1 μ x) _
    (G.neg_mem_lie (current_mem_lie hG (a0 S) (fun μ x => (hP μ x).1) μ x)))
  show (aC S)⁻¹ • (Ad (P.Ub μ x) (ψ' (x + unit _ μ)) - ψ' x) ∈ G.lie
  rw [show (aC S)⁻¹ = (((a0 S)⁻¹ : ℝ) : ℂ) from (Complex.ofReal_inv _).symm, sub_eq_add_neg]
  exact G.smul_mem_lie (hG.add_mem _ (G.Ad_mem_lie (hP μ x).1 (hψ _)) _ (G.neg_mem_lie (hψ x))) _

/-- **The forms of a moved pair** (`explicitConditions_step`). -/
def BaseForms.move (hG : G.LieInput) (Ub U : Config N (SequenceAverages.N0 S)) (F : BaseForms N S) (A : Form1 N (SequenceAverages.N0 S))
    (ψ' : Form0 N (SequenceAverages.N0 S)) : BaseForms N S :=
  ⟨RetainedSmallField.movedForm S A F.A, F.K + D1 (aC S) Ub A, F.ψ + ψ', pMoved S hG Ub U F.p A ψ', F.base⟩

theorem Dfw_mem_lie {U : Config N (SequenceAverages.N0 S)} (hG : G.LieInput) (hU : ∀ μ x, U μ x ∈ G.carrier) {ψ : Form0 N (SequenceAverages.N0 S)}
    (hψ : ∀ x, ψ x ∈ G.lie) (μ : Fin 4) (x : Fine) : Dfw (aC S) U μ ψ x ∈ G.lie := by
  show (aC S)⁻¹ • (Ad (U μ x) (ψ (x + unit _ μ)) - ψ x) ∈ G.lie
  rw [show (aC S)⁻¹ = (((a0 S)⁻¹ : ℝ) : ℂ) from (Complex.ofReal_inv _).symm, sub_eq_add_neg]
  exact G.smul_mem_lie (hG.add_mem _ (G.Ad_mem_lie (hU μ x) (hψ _)) _ (G.neg_mem_lie (hψ x))) _

theorem Ds2_mem_lie {U : Config N (SequenceAverages.N0 S)} (hG : G.LieInput) (hU : ∀ μ x, U μ x ∈ G.carrier) {K : Form2 N (SequenceAverages.N0 S)}
    (hK : ∀ μ ν x, K μ ν x ∈ G.lie) (μ : Fin 4) (x : Fine) : Ds2 (aC S) U K μ x ∈ G.lie := by
  unfold Ds2
  refine Finset.sum_induction _ (· ∈ G.lie) (fun a b ha hb => hG.add_mem a ha b hb) G.zero_mem_lie fun ν _ => ?_
  split_ifs
  · exact Dbw_mem_lie hG (a0 S) hU ν (hK ν μ) x
  · exact G.zero_mem_lie

/-- The forms of a real moved pair are real. -/
theorem FormsReal.move {P : PairData S N} (hP : P.IsReal G) (hU : ∀ μ x, P.U μ x ∈ G.carrier) {X Y : Set (Tor (ellT S.L S.mT))} (hX : X ⊆ Y)
    {F : BaseForms N S} (hF : FormsReal G Y F) {A : Form1 N (SequenceAverages.N0 S)} {ψ' : Form0 N (SequenceAverages.N0 S)} (hA : ∀ μ x, A μ x ∈ G.lie)
    (hψ : ∀ x, ψ' x ∈ G.lie) (hs : ∀ μ, ∀ x ∈ bondsOf (fineSet S X) μ, ‖aC S • A μ x‖ + ‖aC S • F.A μ x‖ < 1 / 10) :
    FormsReal G X (F.move hG P.Ub P.U A ψ') := by
  have hUb : ∀ μ x, P.Ub μ x ∈ G.carrier := fun μ x => (hP μ x).1
  have hf : fineSet S X ⊆ fineSet S Y := preimage_mono hX
  have hsub : ∀ {M M' : Mat}, M ∈ G.lie → M' ∈ G.lie → M - M' ∈ G.lie := fun h1 h2 => by
    rw [sub_eq_add_neg]; exact hG.add_mem _ h1 _ (G.neg_mem_lie h2)
  have hD1 : ∀ μ ν x, D1 (aC S) P.Ub A μ ν x ∈ G.lie := fun μ ν x => hsub (Dfw_mem_lie hG hUb (hA ν) μ x) (Dfw_mem_lie hG hUb (hA μ) ν x)
  refine ⟨fun μ x hx => ?_, fun μ ν x hne hx => hG.add_mem _ (hF.K μ ν x hne (plaqIn_mono S hf hx)) _ (hD1 μ ν x),
    fun x hx => hG.add_mem _ (hF.ψ x (hf hx)) _ (hψ x), fun μ x hx => ?_, fun μ x hx => hF.base μ x ⟨hf hx.1, hf hx.2⟩⟩
  · show (aC S)⁻¹ • psi (aC S • A μ x) (aC S • F.A μ x) ∈ G.lie
    rw [show (aC S)⁻¹ = (((a0 S)⁻¹ : ℝ) : ℂ) from (Complex.ofReal_inv _).symm]
    exact G.smul_mem_lie (GaugeGroup.psi_mem_lie hG (G.smul_mem_lie (hA μ x) (a0 S)) (G.smul_mem_lie (hF.A μ x ⟨hf hx.1, hf hx.2⟩) (a0 S)) (hs μ x hx)) _
  · show F.p μ x + (Ds2 (aC S) P.Ub (D1 (aC S) P.Ub A) μ x - Ds2 (aC S) P.U (D1 (aC S) P.Ub A) μ x) +
      (D0 (aC S) P.Ub ψ' μ x - D0 (aC S) P.U ψ' μ x) + Fcur S hG P.Ub A μ x ∈ G.lie
    refine hG.add_mem _ (hG.add_mem _ (hG.add_mem _ (hF.p μ x (isInteriorBond_mono hf hx)) _ (hsub (Ds2_mem_lie hG hUb hD1 μ x) (Ds2_mem_lie hG hU hD1 μ x)))
      _ (hsub (Dfw_mem_lie hG hUb hψ μ x) (Dfw_mem_lie hG hU hψ μ x))) _ (hsub (hsub ?_ ?_) (Ds2_mem_lie hG hUb hD1 μ x))
    · exact current_mem_lie hG (a0 S) (expMul_mem_carrier (a0 S) hA hUb) μ x
    · exact current_mem_lie hG (a0 S) hUb μ x

/-- The forms of a moved pair are holomorphic. -/
theorem FormsAnalyticAt.move {z₀ : ℂ} {Ubz : ℂ → Config N (SequenceAverages.N0 S)} (hUb : ∀ μ x, AnalyticAt ℂ (fun z => (Ubz z μ x : Mat)) z₀)
    (U : Config N (SequenceAverages.N0 S)) {X Y : Set (Tor (ellT S.L S.mT))} (hX : X ⊆ Y) {F : ℂ → BaseForms N S} (hF : FormsAnalyticAt Y F z₀)
    {A : ℂ → Form1 N (SequenceAverages.N0 S)} {ψ' : ℂ → Form0 N (SequenceAverages.N0 S)} (hA : ∀ μ x, AnalyticAt ℂ (fun z => A z μ x) z₀)
    (hψ : ∀ x, AnalyticAt ℂ (fun z => ψ' z x) z₀) (hs : ∀ μ, ∀ x ∈ bondsOf (fineSet S X) μ, ‖aC S • A z₀ μ x‖ + ‖aC S • (F z₀).A μ x‖ ≤ 1 / 8) :
    FormsAnalyticAt X (fun z => (F z).move hG (Ubz z) U (A z) (ψ' z)) z₀ := by
  have hf : fineSet S X ⊆ fineSet S Y := preimage_mono hX
  have hD1 := D1_family_analyticAt (aC S) Ubz A hUb hA
  have hc : ∀ μ x, AnalyticAt ℂ (fun _ : ℂ => (U μ x : Mat)) z₀ := fun _ _ => analyticAt_const
  refine ⟨fun μ x hx => ?_, fun μ ν x hne hx => (hF.K μ ν x hne (plaqIn_mono S hf hx)).add (hD1 μ ν x), fun x hx => (hF.ψ x (hf hx)).add (hψ x),
    fun μ x hx => ?_, fun μ x hx => hF.base μ x ⟨hf hx.1, hf hx.2⟩⟩
  · exact (analyticAt_psi_comp ((hA μ x).fun_const_smul (c := aC S)) ((hF.A μ x ⟨hf hx.1, hf hx.2⟩).fun_const_smul (c := aC S)) (hs μ x hx)).fun_const_smul
  · have hDD := Ds2_family_analyticAt (aC S) Ubz (fun z => D1 (aC S) (Ubz z) (A z)) hUb hD1 μ x
    exact (((hF.p μ x (isInteriorBond_mono hf hx)).add (hDD.sub (Ds2_family_analyticAt (aC S) (fun _ => U) (fun z => D1 (aC S) (Ubz z) (A z)) hc hD1 μ x))).add
      ((Dfw_family_analyticAt (aC S) Ubz ψ' hUb hψ μ x).sub (Dfw_family_analyticAt (aC S) (fun _ => U) ψ' hc hψ μ x))).add
      (((current_family_analyticAt (aC S) hG (fun z => expMul (aC S) (A z) (Ubz z)) (expMul_family_analyticAt (aC S) Ubz A hUb hA) μ x).sub
        (current_family_analyticAt (aC S) hG Ubz hUb μ x)).sub hDD)

/-- **The moved pairs over a joined pair**, if the moves over the pairs of the first class with the same bounds lead into the second class. -/
theorem JoinedToReal.move {𝔓 𝔓' : Set (PairData S N × BaseForms N S)} {p : PairData S N × BaseForms N S} {Q : PairSetting hG S}
    (hU : ∀ μ x, p.1.U μ x ∈ G.carrier) (h : JoinedToReal G 𝔓 p) {n j : ℕ}
    {Ω : ℕ → Set (Tor (ellT S.L S.mT))} {X : Set (Tor (ellT S.L S.mT))} (hX : X ⊆ p.1.X) {b : ℝ} {A : Form1 N (SequenceAverages.N0 S)}
    {ψ' : Form0 N (SequenceAverages.N0 S)} (hA : IsMoveField Q n X p.1.U b A ψ') (hAs : ∀ μ, ∀ x ∈ bondsOf (fineSet S X) μ, ‖aC S • A μ x‖ ≤ 1 / 32)
    (hFs : ∀ p' ∈ 𝔓, p'.1.j = p.1.j → p'.1.Ω = p.1.Ω → p'.1.X = p.1.X → ∀ μ, ∀ x ∈ bondsOf (fineSet S X) μ, ‖aC S • p'.2.A μ x‖ ≤ 1 / 32)
    (hm : ∀ p' ∈ 𝔓, p'.1.j = p.1.j → p'.1.Ω = p.1.Ω → p'.1.X = p.1.X → p'.1.U = p.1.U → ∀ B φ, IsMoveField Q n X p.1.U b B φ →
      (p'.1.move hG j Ω X B φ, p'.2.move hG p'.1.Ub p'.1.U B φ) ∈ 𝔓') :
    JoinedToReal G 𝔓' (p.1.move hG j Ω X A ψ', p.2.move hG p.1.Ub p.1.U A ψ') := by
  obtain ⟨Pz, Fz, hP, hF, h1, h2, h3, h4⟩ := h
  have hAz : ∀ z : ℂ, ∀ μ x, AnalyticAt ℂ (fun z => matLine (A μ x) z) z := fun z μ x => analyticAt_matLine _ analyticAt_id
  have hψz : ∀ z : ℂ, ∀ x, AnalyticAt ℂ (fun z => matLine (ψ' x) z) z := fun z x => analyticAt_matLine _ analyticAt_id
  have hseg : ∀ y ∈ Icc (-1 : ℝ) 1, ∀ μ, ∀ x ∈ bondsOf (fineSet S X) μ, ‖aC S • matLine (A μ x) (y * Complex.I)‖ ≤ 1 / 32 := fun y hy μ x hx => by
    rw [norm_smul]
    refine (mul_le_mul_of_nonneg_left (norm_matLine_segment _ hy) (norm_nonneg _)).trans ?_
    rw [← norm_smul]; exact hAs μ x hx
  have hFsm : ∀ y ∈ Icc (-1 : ℝ) 1, ∀ μ, ∀ x ∈ bondsOf (fineSet S X) μ, ‖aC S • (Fz (y * Complex.I)).A μ x‖ ≤ 1 / 32 := fun y hy =>
    hFs (Pz (y * Complex.I), Fz (y * Complex.I)) (h4 y hy) (h1 (y * Complex.I)).1 (h1 (y * Complex.I)).2.1 (h1 (y * Complex.I)).2.2.1
  have eA : (fun μ x => matLine (A μ x) Complex.I) = A := funext fun μ => funext fun x => matLine_I hG (hA.form_mem μ x)
  have eψ : (fun x => matLine (ψ' x) Complex.I) = ψ' := funext fun x => matLine_I hG (hA.fun_mem x)
  refine ⟨fun z => (Pz z).move hG j Ω X (fun μ x => matLine (A μ x) z) fun x => matLine (ψ' x) z,
    fun z => (Fz z).move hG (Pz z).Ub p.1.U (fun μ x => matLine (A μ x) z) fun x => matLine (ψ' x) z, ?_, ?_, fun z => ⟨rfl, rfl, rfl, (h1 z).2.2.2⟩,
    fun y hy => ?_, ?_, fun y hy => ?_⟩
  · show (Pz Complex.I).move hG j Ω X (fun μ x => matLine (A μ x) Complex.I) (fun x => matLine (ψ' x) Complex.I) = _
    rw [hP, eA, eψ]
  · show (Fz Complex.I).move hG (Pz Complex.I).Ub p.1.U (fun μ x => matLine (A μ x) Complex.I) (fun x => matLine (ψ' x) Complex.I) = _
    rw [hP, hF, eA, eψ]
  · obtain ⟨a1, a2, a3⟩ := h2 y hy
    refine ⟨fun μ x => ?_, fun μ x => ?_, a3.move (hG := hG) (Ubz := fun z => (Pz z).Ub) a1 p.1.U hX (hAz _) (hψz _) fun μ x hx => ?_⟩
    · refine (expMul_family_analyticAt (aC S) (fun z => (Pz z).Ub) (fun z μ x => matLine (A μ x) z) a1 (hAz _) μ x).congr
        (Filter.Eventually.of_forall fun z => ?_)
      show ((expU ((Complex.I * aC S) • matLine (A μ x) z) * (Pz z).Ub μ x : (Mat)ˣ) : Mat) =
        ((expU (Complex.I • ((a0 S : ℂ) • matLine (A μ x) z)) * (Pz z).Ub μ x : (Mat)ˣ) : Mat)
      rw [mul_smul]
    · exact movedSecond_family_analyticAt S hG (fun z => (Pz z).Ub) (fun z => (Pz z).J) (fun z μ x => matLine (A μ x) z) (fun z x => matLine (ψ' x) z)
        a1 a2 (hAz _) (hψz _) μ x
    · linarith only [hseg y hy μ x hx, hFsm y hy μ x hx]
  · -- the real parameters near zero
    have h00 : (0 : ℝ) ∈ Icc (-1 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
    have e0 : (((0 : ℝ) : ℂ) * Complex.I) = ((0 : ℝ) : ℂ) := by simp
    have hc : ∀ {f : ℂ → Mat}, AnalyticAt ℂ f (((0 : ℝ) : ℂ) * Complex.I) → ContinuousAt (fun r : ℝ => f r) 0 := fun {f} hf => by
      rw [e0] at hf
      exact ContinuousAt.comp (f := fun r : ℝ => (r : ℂ)) (g := f) hf.continuousAt Complex.continuous_ofReal.continuousAt
    have hsm : ∀ᶠ r : ℝ in 𝓝 0, ∀ μ x, x ∈ bondsOf (fineSet S X) μ → ‖aC S • matLine (A μ x) r‖ + ‖aC S • (Fz r).A μ x‖ < 1 / 10 := by
      refine Filter.eventually_all.2 fun μ => Filter.eventually_all.2 fun x => ?_
      by_cases hx : x ∈ bondsOf (fineSet S X) μ
      · have c1 := ((hc (hAz _ μ x)).const_smul (aC S)).norm.add ((hc ((h2 0 h00).2.2.A μ x ⟨hX hx.1, hX hx.2⟩)).const_smul (aC S)).norm
        have b1 := hseg 0 h00 μ x hx
        have b2 := hFsm 0 h00 μ x hx
        rw [e0] at b1 b2
        exact (c1.eventually (gt_mem_nhds (by linarith only [b1, b2] :
          ‖aC S • matLine (A μ x) ((0 : ℝ) : ℂ)‖ + ‖aC S • (Fz ((0 : ℝ) : ℂ)).A μ x‖ < 1 / 10))).mono fun r hr _ => hr
      · exact Filter.Eventually.of_forall fun r hx' => absurd hx' hx
    filter_upwards [h3, hsm] with r hr hs
    have hAr : ∀ μ x, matLine (A μ x) (r : ℂ) ∈ G.lie := fun μ x => matLine_real hG (hA.form_mem μ x) r
    have hψr : ∀ x, matLine (ψ' x) (r : ℂ) ∈ G.lie := fun x => matLine_real hG (hA.fun_mem x) r
    have h5 := FormsReal.move (hG := hG) hr.1 (by rw [(h1 r).2.2.2]; exact hU) hX hr.2 hAr hψr fun μ x hx => hs μ x hx
    rw [(h1 r).2.2.2] at h5
    exact ⟨move_real hr.1 hAr hψr j Ω X, h5⟩
  · obtain ⟨e1, e2, e3, e4⟩ := h1 (y * Complex.I)
    have h5 := hm (Pz (y * Complex.I), Fz (y * Complex.I)) (h4 y hy) e1 e2 e3 e4 (fun μ x => matLine (A μ x) (y * Complex.I))
      (fun x => matLine (ψ' x) (y * Complex.I)) (hA.segment hU hy)
    show ((Pz (y * Complex.I)).move hG j Ω X (fun μ x => matLine (A μ x) (y * Complex.I)) (fun x => matLine (ψ' x) (y * Complex.I)),
      (Fz (y * Complex.I)).move hG (Pz (y * Complex.I)).Ub p.1.U (fun μ x => matLine (A μ x) (y * Complex.I)) (fun x => matLine (ψ' x) (y * Complex.I))) ∈ 𝔓'
    rw [← e4]
    exact h5

/-- **The moved pairs over a joined pair** of a class whose pairs satisfy the explicit conditions with factors of at most one. -/
theorem JoinedToReal.move_explicit {𝔓 𝔓' : Set (PairData S N × BaseForms N S)} {p : PairData S N × BaseForms N S} {Q : PairSetting hG S} {ρ : StepRadii}
    (hρ : ρ.IsValid N S.L) (h0 : p.1.Ω 0 = Set.univ) (h : JoinedToReal G 𝔓 p)
    (hE : ∀ p' ∈ 𝔓, ∃ d : ℕ → ℝ, (∀ i, d i ≤ 1) ∧ ExplicitConditions S G Q.βd p'.1.Ω p'.1.j p'.1.X d ρ.ρ₀ ρ.ρ₁ ρ.CJ p'.1.Ub p'.1.J p'.1.U p'.2.A p'.2.K p'.2.ψ p'.2.p)
    {n j : ℕ} {Ω : ℕ → Set (Tor (ellT S.L S.mT))} {X : Set (Tor (ellT S.L S.mT))} (hX : X ⊆ p.1.X) {A : Form1 N (SequenceAverages.N0 S)}
    {ψ' : Form0 N (SequenceAverages.N0 S)} (hA : IsMoveField Q n X p.1.U (ρ.ρ₂ n) A ψ')
    (hm : ∀ p' ∈ 𝔓, p'.1.j = p.1.j → p'.1.Ω = p.1.Ω → p'.1.X = p.1.X → p'.1.U = p.1.U → ∀ B φ, IsMoveField Q n X p.1.U (ρ.ρ₂ n) B φ →
      (p'.1.move hG j Ω X B φ, p'.2.move hG p'.1.Ub p'.1.U B φ) ∈ 𝔓') :
    JoinedToReal G 𝔓' (p.1.move hG j Ω X A ψ', p.2.move hG p.1.Ub p.1.U A ψ') := by
  have hL1 : (1 : ℝ) ≤ S.L := by exact_mod_cast S.Lpos
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne N)
  have hsm : ∀ i, ρ.ρ₀ i + ρ.ρ₁ i ≤ 1 / 32 := fun i => by
    have h0 := add_nonneg (hρ.ρ₀_nonneg i) (hρ.ρ₁_nonneg i)
    have h1 : 1 / (512 * Real.sqrt N) ≤ 1 / 32 := one_div_le_one_div_of_le (by norm_num) (by linarith only [Real.one_le_sqrt.2 hN1])
    exact (le_mul_of_one_le_left h0 (one_le_pow₀ hL1)).trans ((hρ.small i).trans h1)
  have ha0 : ∀ i, a0 S ≤ sp S.L S.k i := fun i => by
    have e : sp S.L S.k 0 = a0 S := by simp [sp, a0]
    rw [← e]; unfold sp
    exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hL1 (Nat.zero_le i)) (eta_pos S.Lpos).le
  have hna : ∀ {i : ℕ} {M : Mat} {t : ℝ}, sp S.L S.k i * ‖M‖ ≤ t → ‖aC S • M‖ ≤ t := fun {i M t} hM => by
    rw [norm_smul, show ‖aC S‖ = a0 S from by rw [aC, Complex.norm_real, Real.norm_of_nonneg (a0_pos S).le]]
    exact (mul_le_mul_of_nonneg_right (ha0 i) (norm_nonneg M)).trans hM
  have hc1 : ρ.c ≤ 1 := by
    have h1 : (1 : ℝ) ≤ (13 + 3 * (1024 * N)) * ρ.CJ * ρ.Cα :=
      one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le (by linarith only [hN1]) hρ.one_le_CJ) hρ.one_le_Cα
    have h2 := le_mul_of_one_le_left hρ.c_nonneg h1
    have h3 := mul_le_mul hρ.lt_one.le hρ.β_le hρ.β_nonneg (by norm_num)
    linarith only [h2, h3, hρ.step]
  have hU : ∀ μ x, p.1.U μ x ∈ G.carrier := (hE p h.mem).elim fun d hd => hd.2.real_mem
  refine h.move hU hX hA (fun μ x hx => ?_) (fun p' hp' e1 e2 e3 μ x hx => ?_) hm
  · have h1 := (mul_le_mul_of_nonneg_left (le_supOn (P := fun q : Fin 4 × Fine => q.2 ∈ bondsOf (fineSet S X) q.1) (f := fun q => ‖A q.1 q.2‖) (a := (μ, x)) hx)
      (Lattices.sp_pos (k := S.k) S.Lpos n).le).trans hA.form.sup
    have h2 : ρ.ρ₂ n ≤ ρ.ρ₀ n := mul_le_of_le_one_left (hρ.ρ₀_nonneg n) hc1
    exact (hna h1).trans (h2.trans ((le_add_of_nonneg_right (hρ.ρ₁_nonneg n)).trans (hsm n)))
  · obtain ⟨d, hd, hq⟩ := hE p' hp'
    obtain ⟨m, hm, -⟩ := exists_inLayer (show p'.1.Ω 0 = Set.univ by rw [e2]; exact h0) p'.1.j x
    have hs : fineSet S X ⊆ fineSet S p'.1.X := preimage_mono (by rw [e3]; exact hX)
    have h1 := hq.form_sup m x hm μ ⟨hs hx.1, hs hx.2⟩
    exact (hna h1).trans ((mul_le_of_le_one_left (hρ.ρ₁_nonneg m) (hd m)).trans ((le_add_of_nonneg_left (hρ.ρ₀_nonneg m)).trans (hsm m)))

/-! ### The sets of the constructions -/

/-- **The form of the base of a pair** (`def:evaluation-pairs`): the base of the root `r` is `e^{ia₀𝐒}U` on the bonds of the domain of the pair, with the form `𝐒` which the pair carries, and `a₀‖𝐒‖ ≤ 1/8`, so that `𝐒` is determined by the base. -/
def Root.HasBaseForm (r : Root S N) (p : PairData S N × BaseForms N S) : Prop :=
  ∀ μ, ∀ x ∈ bondsOf (fineSet S p.1.X) μ, r.W μ x = expMul (aC S) p.2.base p.1.U μ x ∧ SequenceAverages.a0 S * ‖p.2.base μ x‖ ≤ 1 / 8

omit [NeZero N] in
/-- The equation for the base passes to every pair on a smaller domain with the same gauge field, the same form of the base, and a root with the same base. -/
theorem Root.HasBaseForm.mono {r r' : Root S N} {p p' : PairData S N × BaseForms N S} (h : r.HasBaseForm p) (hW : r'.W = r.W) (hX : p'.1.X ⊆ p.1.X) (hU : p'.1.U = p.1.U)
    (hB : p'.2.base = p.2.base) : r'.HasBaseForm p' := fun μ x hx => by
  rw [hW, hU, hB]
  exact h μ x ⟨hX hx.1, hX hx.2⟩

omit [NeZero N] in
/-- A root whose base is the gauge field has the form zero. -/
theorem Root.hasBaseForm_zero {r : Root S N} {p : PairData S N × BaseForms N S} (hW : r.W = p.1.U) (hB : p.2.base = 0) : r.HasBaseForm p := fun μ x _ => by
  rw [hW, hB, expMul_zero']
  exact ⟨rfl, by simp only [Pi.zero_apply, norm_zero, mul_zero]; norm_num⟩

/-- **The sets `𝔈_j(X; θρ)` and `𝔈_j(X; ρ)` with the forms of the explicit conditions.** -/
def formedSet (Q : PairSetting hG S) (ρ : StepRadii) (𝓡 : Set (Root S N)) (s : PairSize) : Set (PairData S N × BaseForms N S) :=
  {p | (∃ r tw R, Formed.InSet Q ρ 𝓡 s r tw p.1 R ∧ r.HasBaseForm p) ∧
    ExplicitConditions S G Q.βd p.1.Ω p.1.j p.1.X (ρ.factor s p.1.j) ρ.ρ₀ ρ.ρ₁ ρ.CJ p.1.Ub p.1.J p.1.U p.2.A p.2.K p.2.ψ p.2.p}

/-- **A pair is joined to real pairs** within `𝔈_j(X; θρ)` or `𝔈_j(X; ρ)`, with some forms of the explicit conditions. -/
def PairData.IsJoined (Q : PairSetting hG S) (ρ : StepRadii) (𝓡 : Set (Root S N)) (s : PairSize) (P : PairData S N) : Prop :=
  ∃ F, JoinedToReal G (formedSet Q ρ 𝓡 s) (P, F)

/-- **`lem:step-pairs`(i) for joined pairs**: a move leads from the pairs of `𝔈_{n+1}(·; ρ)` to those of `𝔈_j(X; θρ)`. -/
theorem JoinedToReal.move_formedSet {Q : PairSetting hG S} {ρ : StepRadii} {𝓡 : Set (Root S N)} {p : PairData S N × BaseForms N S}
    (hc : G.carrier ≤ G.complexified) (hL : 28 ≤ S.L) (hM : 1 ≤ S.mM) (hρ : ρ.IsValid N S.L) (hsep : p.1.IsSeparated)
    {n j : ℕ} (hn : n + 1 ≤ S.k) (hPj : p.1.j = n + 1) (hjn : j ≤ n) (h : JoinedToReal G (formedSet Q ρ 𝓡 .large) p)
    {Ω : ℕ → Set (Tor (ellT S.L S.mT))} {X : Set (Tor (ellT S.L S.mT))} (hb : IsBelow p.1 j Ω X)
    (hE2 : LayerGauges S G Q.Br Ω j X (fun i => ρ.θ * ρ.ρ₀ i) p.1.U) {A : Form1 N (SequenceAverages.N0 S)} {ψ' : Form0 N (SequenceAverages.N0 S)}
    (hA : IsMoveField Q n X p.1.U (ρ.ρ₂ n) A ψ') :
    JoinedToReal G (formedSet Q ρ 𝓡 .strict) (p.1.move hG j Ω X A ψ', p.2.move hG p.1.Ub p.1.U A ψ') := by
  refine h.move_explicit hρ hsep.zero (fun p' hp' => ⟨_, fun i => layerFactorPlus_le_one (by linarith only [hρ.half_le]) hρ.lt_one.le hρ.β_nonneg
    (by linarith only [hρ.β_le]) _ i, hp'.2⟩) hb.set hA fun p' hp' e1 e2 e3 e4 B φ hB => ?_
  obtain ⟨⟨r, tw, R, hP'⟩, hq⟩ := hp'
  have hsep' : p'.1.IsSeparated := ⟨e2 ▸ hsep.zero, by rw [e1, e2]; exact hsep.sep⟩
  have hj' : p'.1.j = n + 1 := e1.trans hPj
  have hb' : IsBelow p'.1 j Ω X := ⟨hb.scale.trans_eq e1.symm, hb.zero, hb.anti, by rw [e2]; exact hb.seq, by rw [e3]; exact hb.set⟩
  rw [← e4] at hB hE2
  refine ⟨⟨r, false, _, hP'.1.move hc hL hM hρ hsep' hn hj' hjn hb' hE2 hB, hP'.2.mono rfl hb'.set rfl rfl⟩, ?_⟩
  rw [hj'] at hq
  have h5 := explicitConditions_step hG hc Q hL hM (Nat.le_of_succ_le hn) hjn hsep'.zero hb.zero (fun i hi => hsep'.sep i (by omega)) hb'.seq hb'.set hρ.half_le
    hρ.lt_one.le hρ.β_nonneg hρ.β_le hρ.ρ₀_nonneg hρ.ρ₁_nonneg hρ.growth₀ hρ.growth₁ le_rfl hρ.one_le_CJ hρ.one_le_Cα hρ.c_nonneg hρ.ρ₀_le
    (hρ.step.trans_eq (sub_zero _).symm) hρ.small hq hB.form_mem hB.form hB.fun_mem hB.fun_sup hB.fun_holder
  simp only [zero_mul, sub_zero] at h5
  exact h5

end CoreLean.WilsonLoop

end
