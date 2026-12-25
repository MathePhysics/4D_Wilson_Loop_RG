module

public import CoreLean.LAIIF13
public import CoreLean.LAIIFC13
public import CoreLean.LAA2Final
public import CoreLean.LAStepGridPV
public import CoreLean.LAStepLift
public import CoreLean.WilsonLoop.Core.RangedFieldBounds

@[expose] public section

/-!
# The field of the potentials under a grid map

Core (`BALABAN_CORE.tex`), the step on the grid maps of the proof of `prop:r-potentials-pairs`: "the field `𝓗°(q; s; A)` at the transported
quadruple, parameters, and function is the transport of the field". For two settings of the step with a grid map (`StepGrid`) the field
`rangedField` of a centre `X` with the parameters of the cubes of `W` in the first setting and that of the images in the second are carried
into each other. It is the transport of the constituent functions of the localised action (`consFQ_lift_at`), read at the characteristic
function of the carried forms.

* `centreField_eq_fieldQ`: the field with a centre as the field of a lift.
* `StepGrid.rangedField_carried`: the transport.
-/

open Set
open scoped Classical Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open Lattices SeqDom SequenceAverages SequenceIndex RetainedGauge RetainedVariational MultiscaleAverages LatticePaths WalkLocal
  BlockFormDirichlet PairConcrete RemainderLocal ParamExp WalkFamilies WalkBridge RetainedSmallField RetainedUnit GridMaps GridMaps.WGrid

variable {N : ℕ} [NeZero N] {G : GaugeGroup N}

/-- A point has a property if every function which is one on the points with the property is one at it. -/
theorem of_forall_eq_one {α : Type*} {P : α → Prop} {x : α} (h : ∀ K : α → ℂ, (∀ y, P y → K y = 1) → K x = 1) : P x := by
  by_contra hx
  exact one_ne_zero ((h (fun y => if P y then 1 else 0) fun y hy => ite_eq_left hy).symm.trans (ite_eq_right hx))

section Lift

variable {S : SeqDom} {n mw : ℕ} {hmw' : mw ≤ (oldSeq S n).mM} {hC : RetainedBaseCells (oldSeq S n) mw}

set_option hygiene false in
local notation "TT" => WalkFamilies.walkSeq S n mw hmw' hC

/-- **The field with a centre as the field of a lift.** -/
theorem centreField_eq_fieldQ {hM : 12 ≤ (TT).L ^ (TT).mM} {hR : 12 * (TT).L ≤ (TT).R}
    (hD : GridDirichlet (TT) hM hR (Set.univ : Set (Tor (ellT (TT).L (TT).mT)))) {RW : ℕ}
    {IH I0 IT : Type} (ωH : IH → RWalk hD RW)
    (KH : IH → Quad (TT) N → (LBond (TT) → Matrix (Fin N) (Fin N) ℂ) →L[ℂ] Form1 N (SequenceAverages.N0 (TT)))
    (ω0 : I0 → RWalk hD RW)
    (K0 : I0 → Quad (TT) N → (LBond (TT) → Matrix (Fin N) (Fin N) ℂ) →L[ℂ] Form1 N (SequenceAverages.N0 (TT)))
    (ωT : IT → RWalk hD RW)
    (KT : IT → Quad (TT) N → (Form2 N (SequenceAverages.N0 (TT)) × Form0 N (SequenceAverages.N0 (TT)) ×
      Form1 N (SequenceAverages.N0 (TT))) →L[ℂ] Form1 N (SequenceAverages.N0 (TT)))
    (a₃ a₅ : ℝ) (hG : G.LieInput) (hmn : S.mM + n ≤ (TT).mT + (TT).k) (C σ : Finset (Tor (ellT (TT).L (TT).mT)))
    (σ' : Finset (centreSigma0 S n mw hmw' hC hmn C)) (hσ : finT σ' = σ)
    (cset : Finset (Fin 4 × CoarseL (hS S) S.mT S.k n)) (bset : Finset (Fin 4 × FineL (hS S) S.mT S.k n))
    (rM g : ℝ) (Φ : Quad (TT) N) (A : Form1 N (nn (hS S) S.mT S.k n)) (s : centreSigma0 S n mw hmw' hC hmn C → ℂ)
    (t : σ → ℂ) (ht : ∀ (c : centreSigma0 S n mw hmw' hC hmn C) (hc : c.1 ∈ σ), t ⟨c.1, hc⟩ = s c) :
    centreField S n mw hmw' hC hD ωH KH ω0 K0 ωT KT a₃ a₅ hG cset bset rM g Φ C σ t A =
      fieldQ S n mw hmw' hC hD ωH KH ω0 K0 ωT KT a₃ a₅ hG hmn C σ' cset bset rM g Φ A s := by
  subst hσ
  have e : t = restrLift σ' s := by
    funext c
    exact ht ⟨c.1, finT_sub σ' c.2⟩ c.2
  subst e
  rfl

end Lift

section Grid

variable {hG : G.LieInput} {R₀ : SeqDom} {P₀ : DerivedConstants hG R₀.L} {ν : SettingNumbers} {κ mm aV0 aV1 B₃ εBF cloc : ℝ} {k n mM : ℕ}
  {𝒢 𝒢' : StepGeometry hG R₀ P₀ ν κ mm aV0 aV1 B₃ εBF cloc k n mM} {rM : ℝ} {F : WalkNums}
  {mw : ℕ} {hmw : mw ≤ (oldSeq 𝒢.S n).mM} {hC : RetainedBaseCells (oldSeq 𝒢.S n) mw} {hj : n < 𝒢.S.k}
  {hmw' : mw ≤ (oldSeq 𝒢'.S n).mM} {hC' : RetainedBaseCells (oldSeq 𝒢'.S n) mw} {hj' : n < 𝒢'.S.k}
  {γ B κp c₁₂ C₁₉ a₃ a₅ αb C₁₇ : ℝ}
  {O : StepObjs hG rM F hj hmw hC 𝒢.Q 𝒢.D.U γ B κp c₁₂ C₁₉ a₃ a₅ αb C₁₇}
  {O' : StepObjs hG rM F hj' hmw' hC' 𝒢'.Q 𝒢'.D.U γ B κp c₁₂ C₁₉ a₃ a₅ αb C₁₇} {Z : Set 𝒢.Tr} {Z' : Set 𝒢'.Tr}

set_option hygiene false in
local notation "TT" => WalkFamilies.walkSeq 𝒢.S n mw hmw hC
set_option hygiene false in
local notation "TT'" => WalkFamilies.walkSeq 𝒢'.S n mw hmw' hC'
set_option hygiene false in
local notation "wH" => trip3W (tωP O.hD F.RW F.hRW) (walkZ O.hD F.RW) (tωM O.hD F.hRW F.hRXW)
set_option hygiene false in
local notation "fH" => tKH F.hme O.heM O.hD G hG F.hRW F.hRXW F.γb
set_option hygiene false in
local notation "w0" => trip3W (tωG O.hD F.hRW) (walkZ O.hD F.RW) (tωY O.hD F.hRW F.hRXW)
set_option hygiene false in
local notation "f0" => tKH0 F.hme O.heM O.hD G hG F.hRW F.hRXW F.γb
set_option hygiene false in
local notation "wT" => tωGt O.hD F.hRW F.hRXW
set_option hygiene false in
local notation "fT" => tKGt F.hme O.heM O.hD G hG F.hRW F.hRXW F.γb
set_option hygiene false in
local notation "wH'" => trip3W (tωP O'.hD F.RW F.hRW) (walkZ O'.hD F.RW) (tωM O'.hD F.hRW F.hRXW)
set_option hygiene false in
local notation "fH'" => tKH F.hme O'.heM O'.hD G hG F.hRW F.hRXW F.γb
set_option hygiene false in
local notation "w0'" => trip3W (tωG O'.hD F.hRW) (walkZ O'.hD F.RW) (tωY O'.hD F.hRW F.hRXW)
set_option hygiene false in
local notation "f0'" => tKH0 F.hme O'.heM O'.hD G hG F.hRW F.hRXW F.γb
set_option hygiene false in
local notation "wT'" => tωGt O'.hD F.hRW F.hRXW
set_option hygiene false in
local notation "fT'" => tKGt F.hme O'.heM O'.hD G hG F.hRW F.hRXW F.γb

/-- **The correspondence of the three families of walks** on the domains `𝔔_ΓX`, the conclusion of `StepGrid.transports`. -/
def _root_.CoreLean.RetainedUnit.StepGrid.WalksCorr (D : StepGrid 𝒢 𝒢' O O' Z Z') (cΓ : ℝ) : Prop :=
  GridMaps.FamTransport D.W.τ D.W.hk (D.W.transportD (N := N)) (D.W.transportF1L D.W.X)
    (QGamXT (hM := D.W.hM) (hR := D.W.hR) (N := N) G F.ccube F.cE F.RX cΓ F.RW D.W.n cΓ γ F.β) (fun ω => ω.X)
    (fun ω => ω.X) wH fH wH' fH' ∧
  GridMaps.FamTransport D.W.τ D.W.hk (D.W.transportD (N := N)) (D.W.transportF1L D.W.X)
    (QGamXT (hM := D.W.hM) (hR := D.W.hR) (N := N) G F.ccube F.cE F.RX cΓ F.RW D.W.n cΓ γ F.β) (fun ω => ω.X)
    (fun ω => ω.X) w0 f0 w0' f0' ∧
  GridMaps.FamTransport D.W.τ D.W.hk (D.W.transportSrcL (N := N) D.W.X) (D.W.transportF1L D.W.X)
    (QGamXT (hM := D.W.hM) (hR := D.W.hR) (N := N) G F.ccube F.cE F.RX cΓ F.RW D.W.n cΓ γ F.β) (fun ω => ω.X)
    (fun ω => ω.X) wT fT wT' fT'

/-- `L^n (28h + 7) ≤ 2L^{m_M+n}`, the condition on the radii of the rows. -/
theorem _root_.CoreLean.RetainedUnit.StepGrid.rows_radius (D : StepGrid 𝒢 𝒢' O O' Z Z') :
    (((2 * hS D.W.T + 1) ^ D.W.n : ℕ) : ℤ) * ((28 * hS D.W.S + 7 : ℕ) : ℤ) ≤ 2 * ((D.W.S.L ^ (D.W.S.mM + D.W.n) : ℕ) : ℤ) := by
  have h1 : 2 * hS D.W.T + 1 = 𝒢.S.L := (SequenceAverages.L_eq 𝒢.S).symm
  have h2 : 28 * hS D.W.S + 7 ≤ 14 * 𝒢.S.L := by
    have h3 : 𝒢.S.L = 2 * hS 𝒢.S + 1 := SequenceAverages.L_eq 𝒢.S
    show 28 * hS 𝒢.S + 7 ≤ 14 * 𝒢.S.L
    omega
  have h4 : 20 * 𝒢.S.L ≤ 𝒢.S.L ^ 𝒢.S.mM := by
    refine le_trans ?_ D.RWM
    have h5 : 1 ≤ 𝒢.S.L ^ mw := Nat.one_le_pow _ _ 𝒢.S.Lpos
    calc 20 * 𝒢.S.L = 20 * 𝒢.S.L * 1 := (mul_one _).symm
      _ ≤ (20 + 2 * F.RW) * 𝒢.S.L * 𝒢.S.L ^ mw := Nat.mul_le_mul (Nat.mul_le_mul_right _ (Nat.le_add_right _ _)) h5
  rw [h1]
  have h6 : 𝒢.S.L ^ n * (28 * hS D.W.S + 7) ≤ 2 * 𝒢.S.L ^ (𝒢.S.mM + n) := by
    rw [pow_add]
    calc 𝒢.S.L ^ n * (28 * hS D.W.S + 7) ≤ 𝒢.S.L ^ n * (2 * 𝒢.S.L ^ 𝒢.S.mM) := Nat.mul_le_mul_left _ (by omega)
      _ = 2 * (𝒢.S.L ^ 𝒢.S.mM * 𝒢.S.L ^ n) := by ring
  exact_mod_cast h6

theorem _root_.CoreLean.RetainedUnit.StepGrid.dvd_N0 (D : StepGrid 𝒢 𝒢' O O' Z Z') :
    D.W.S.L ^ (D.W.S.mM + D.W.n) ∣ SequenceAverages.N0 D.W.T := StepGrid.pow_dvd_N0 𝒢.S hj (m := 𝒢.S.mM + n) (Nat.le_succ _)

theorem _root_.CoreLean.RetainedUnit.StepGrid.dvd_N0' (D : StepGrid 𝒢 𝒢' O O' Z Z') :
    D.W.S.L ^ (D.W.S.mM + D.W.n) ∣ SequenceAverages.N0 D.W.T' := by
  have h := StepGrid.pow_dvd_N0 𝒢'.S hj' (m := 𝒢'.S.mM + n) (Nat.le_succ _)
  rw [StepGrid.L_same 𝒢 𝒢', StepGrid.mM_same 𝒢 𝒢'] at h
  exact h

/-- `2(7h + 2) < 2L^{m_𝕋+k-n}` in both settings. -/
theorem _root_.CoreLean.RetainedUnit.StepGrid.rows_nn (D : StepGrid 𝒢 𝒢' O O' Z Z') :
    2 * ((7 * hS 𝒢.S + 2 : ℕ) : ℤ) < (nn (hS 𝒢.S) 𝒢.S.mT 𝒢.S.k n : ℤ) ∧
      2 * ((7 * hS 𝒢.S + 2 : ℕ) : ℤ) < (nn (hS 𝒢'.S) 𝒢'.S.mT 𝒢'.S.k n : ℤ) := by
  have h0 : ∀ S : SeqDom, 28 ≤ S.L → n < S.k → 2 * (7 * hS S + 2) < nn (hS S) S.mT S.k n := fun S h28 hS' => by
    have h1 : S.L = 2 * hS S + 1 := SequenceAverages.L_eq S
    have h2 : S.L ^ 2 ≤ S.L ^ (S.mT + S.k - n) := Nat.pow_le_pow_right S.Lpos (by have := S.one_le_mT; omega)
    have h3 : 28 * S.L ≤ S.L ^ 2 := by rw [pow_two]; exact Nat.mul_le_mul_right _ h28
    have h4 : nn (hS S) S.mT S.k n = 2 * S.L ^ (S.mT + S.k - n) := by
      rw [h1, Nat.add_sub_assoc hS'.le]; rfl
    rw [h4]
    omega
  have h1 := h0 𝒢.S (by rw [𝒢.L_eq]; exact D.L_ge) hj
  have h2 := h0 𝒢'.S (by rw [𝒢'.L_eq]; exact D.L_ge) hj'
  have h3 : hS 𝒢'.S = hS 𝒢.S := by unfold hS; rw [StepGrid.L_same 𝒢 𝒢']
  exact ⟨by exact_mod_cast h1, by rw [← h3]; exact_mod_cast h2⟩

/-- **The fields of a lift and of its image are carried into each other** (see the module documentation). -/
theorem _root_.CoreLean.RetainedUnit.StepGrid.fieldQ_carried (D : StepGrid 𝒢 𝒢' O O' Z Z') {cΓ : ℝ} (hW : D.WalksCorr cΓ)
    (hZ : 𝒢.ZCond Z) (h27 : 27 ≤ 𝒢.S.R) (h27' : 27 ≤ 𝒢'.S.R) (hγ : 0 ≤ γ) (hcc : F.ccube ≤ 1 / 256) (hκ : 0 < κp) (hC₁₉ : 0 ≤ C₁₉)
    (hmn : 𝒢.S.mM + n ≤ (TT).mT + (TT).k) (hmn' : 𝒢'.S.mM + n ≤ (TT').mT + (TT').k)
    {Y C : Finset (Tor (ellT (TT).L (TT).mT))} (hR : YRegion D.W Y) (hCY : C ⊆ Y)
    {U₁ : Config N (SequenceAverages.N0 (TT))}
    {v₁ : Form1 N (SequenceAverages.N0 (TT)) × Form2 N (SequenceAverages.N0 (TT)) × Form0 N (SequenceAverages.N0 (TT)) ×
      Form1 N (SequenceAverages.N0 (TT))}
    {U' : Config N (SequenceAverages.N0 (TT'))}
    {v' : Form1 N (SequenceAverages.N0 (TT')) × Form2 N (SequenceAverages.N0 (TT')) × Form0 N (SequenceAverages.N0 (TT')) ×
      Form1 N (SequenceAverages.N0 (TT'))}
    (hv : LieCQuad G v₁) (hs : ∀ μ ν x, v₁.2.1 μ ν x = -v₁.2.1 ν μ x) (hv' : LieCQuad G v') (hs' : ∀ μ ν x, v'.2.1 μ ν x = -v'.2.1 ν μ x)
    (hΦ : D.W.QuadCorr (⋃ c ∈ Y, cell (piSide (S := TT) 𝒢.S.mM n) c) (Quad.move U₁ v₁) (Quad.move U' v'))
    (hadm : WalkFamilies.Admissible O.hD F.RW (QXT (hM := O.hM) (hR := O.hR) (N := N) G F.ccube F.cE F.RX γ F.β)
      ((TT).ef ⁻¹' (⋃ c ∈ Y, cell (piSide (S := TT) 𝒢.S.mM n) c)) (Quad.move U₁ v₁))
    (hadmΓ : WalkFamilies.Admissible O.hD F.RW
      (QGamXT (hM := O.hM) (hR := O.hR) (N := N) G F.ccube F.cE F.RX cΓ F.RW n cΓ γ F.β)
      ((TT).ef ⁻¹' (⋃ c ∈ Y, cell (piSide (S := TT) 𝒢.S.mM n) c)) (Quad.move U₁ v₁))
    (g : ℝ) (A : Form1 N (nn (hS 𝒢.S) 𝒢.S.mT 𝒢.S.k n))
    (hsmall : ∀ σ : Finset (Tor (ellT (TT).L (TT).mT)), σ = Y \ C → Real.exp (112 * κp) * retainedTripleSetLayerNorm
      (ZSigma O.hD 𝒢.S.mM n (centreYc 𝒢.S n mw hmw hC C) (σ : Set (Tor (ellT (TT).L (TT).mT)))) (fun _ => 1)
        (rowsOf (ZSigma O.hD 𝒢.S.mM n (centreYc 𝒢.S n mw hmw hC C) (σ : Set (Tor (ellT (TT).L (TT).mT))))
          (rowsQ 𝒢.S n mw hmw hC hG O.σ.cset O.σ.bset rM g (Quad.move U₁ v₁) A)) ≤ c₁₂)
    (w : liftF (centreSigma0 𝒢.S n mw hmw hC hmn C) (Y \ C) → ℂ) (hw : ∀ i, ‖w i‖ < Real.exp κp) :
    D.W.Carried (ZSigma O.hD 𝒢.S.mM n (centreYc 𝒢.S n mw hmw hC C) (finT (liftF (centreSigma0 𝒢.S n mw hmw hC hmn C) (Y \ C))))
      (fieldQ 𝒢.S n mw hmw hC O.hD wH fH w0 f0 wT fT a₃ a₅ hG hmn C (liftF (centreSigma0 𝒢.S n mw hmw hC hmn C) (Y \ C))
        O.σ.cset O.σ.bset rM g (Quad.move U₁ v₁) A (extendSig _ w))
      (fieldQ 𝒢'.S n mw hmw' hC' O'.hD wH' fH' w0' f0' wT' fT' a₃ a₅ hG hmn' (C.image D.W.cellMap)
        (liftF (centreSigma0 𝒢'.S n mw hmw' hC' hmn' (C.image D.W.cellMap)) (Y.image D.W.cellMap \ C.image D.W.cellMap))
        O'.σ.cset O'.σ.bset rM g (Quad.move U' v') (D.W.transportNL A)
        (extendSig _ (w ∘ (centreLiftEquiv (G := D.W) (StepGrid.mM_same 𝒢 𝒢') hmn hmn' D.vdvd
          D.dvd_N0 D.dvd_N0' hR.good C hCY).symm))) := by
  have hLL := StepGrid.L_same 𝒢 𝒢'
  have hMM := StepGrid.mM_same 𝒢 𝒢'
  have hR0 := Real.exp_pos κp
  have hTM : 10 * D.W.S.L ^ D.W.S.mM < D.W.S.L ^ D.W.S.mT := 𝒢.wide
  have hTM' : 10 * D.W.S'.L ^ D.W.S'.mM < D.W.S'.L ^ D.W.S'.mT := 𝒢'.wide
  have hsm := hsm11_of D.W hTM
  have hsm' := hsm11_of' D.W hMM hTM'
  have hsmw := D.W.hsm_of (RW := F.RW) D.RWM hTM
  have hsmw' : 2 * (F.RW + 9 + 1) * D.W.S.L ^ (D.W.mw + D.W.n) < SequenceAverages.N0 D.W.T' := by
    rw [mul_assoc]; exact D.W.hsm_of' D.RWM' hTM'
  have hP0 : (0 : ℤ) ≤ ((D.W.S.L ^ (D.W.S.mM + D.W.n) : ℕ) : ℤ) := Int.natCast_nonneg _
  have hsmP : 2 * ((D.W.S.L ^ (D.W.S.mM + D.W.n) : ℕ) : ℤ) < (SequenceAverages.N0 D.W.T : ℤ) := by linarith only [hsm, hP0]
  have hsmP' : 2 * ((D.W.S.L ^ (D.W.S.mM + D.W.n) : ℕ) : ℤ) < (SequenceAverages.N0 D.W.T' : ℤ) := by linarith only [hsm', hP0]
  have hadm' := admissible_cells_push hMM hmn hR hsmP hsmP' hsmw hsmw' hΦ hadm
  have hsm3 : 2 * (3 * D.W.S.L ^ (D.W.S.mM + D.W.n)) < SequenceAverages.N0 D.W.T := natLt_of_eleven (by norm_num) hsm
  have hsm3' : 2 * (3 * D.W.S.L ^ (D.W.S.mM + D.W.n)) < SequenceAverages.N0 D.W.T' := natLt_of_eleven (by norm_num) hsm'
  have hUτ : ∀ x ∈ D.W.X, ∀ μ, (Quad.move U' v').U (D.W.τ.σ μ) (D.W.τ.map x) = (Quad.move U₁ v₁).U μ x := fun x hx μ => (hΦ.1 x hx).1 μ
  have hrowsY := rowsY_of_region hR hUτ D.rows_radius hsm3 hsm3'
  -- the radii of the rows
  have hQ0 : (0 : ℤ) ≤ (((2 * hS D.W.T + 1) ^ D.W.n : ℕ) : ℤ) := Int.natCast_nonneg _
  have hT0 : (0 : ℤ) ≤ ((hS D.W.T : ℕ) : ℤ) := Int.natCast_nonneg _
  have hDP' : (((2 * hS D.W.T + 1) ^ D.W.n : ℕ) : ℤ) * (28 * ((hS D.W.T : ℕ) : ℤ) + 7) ≤
      2 * ((D.W.S.L ^ (D.W.S.mM + D.W.n) : ℕ) : ℤ) := by
    have h := D.rows_radius
    have e : ((28 * hS D.W.S + 7 : ℕ) : ℤ) = 28 * ((hS D.W.T : ℕ) : ℤ) + 7 := by push_cast; rfl
    rwa [e] at h
  have h6 : 2 * (3 * ((D.W.S.L ^ (D.W.S.mM + D.W.n) : ℕ) : ℤ)) < (SequenceAverages.N0 D.W.T : ℤ) := by exact_mod_cast hsm3
  have h6' : 2 * (3 * ((D.W.S.L ^ (D.W.S.mM + D.W.n) : ℕ) : ℤ)) < (SequenceAverages.N0 D.W.T' : ℤ) := by exact_mod_cast hsm3'
  have hQh : (((2 * hS D.W.T + 1) ^ D.W.n : ℕ) : ℤ) * ((hS D.W.T : ℕ) : ℤ) ≤ 2 * ((D.W.S.L ^ (D.W.S.mM + D.W.n) : ℕ) : ℤ) :=
    (mul_le_mul_of_nonneg_left (by linarith only [hT0]) hQ0).trans hDP'
  have hQD : (((2 * hS D.W.T + 1) ^ D.W.n : ℕ) : ℤ) * (((17 * hS D.W.S + 4 : ℕ) : ℕ) : ℤ) ≤
      2 * ((D.W.S.L ^ (D.W.S.mM + D.W.n) : ℕ) : ℤ) := by
    have e : (((17 * hS D.W.S + 4 : ℕ) : ℕ) : ℤ) = 17 * ((hS D.W.T : ℕ) : ℤ) + 4 := by push_cast; rfl
    rw [e]; exact (mul_le_mul_of_nonneg_left (by linarith only [hT0]) hQ0).trans hDP'
  -- the radius of the linearising step
  have hrad : 0 < a₅ ∧ 4 * a₅ ≤ a₃ := by
    have h := O.pf (centreYc 𝒢.S n mw hmw hC C) ∅ (Finset.coe_empty.subset.trans (Set.empty_subset _)) _ (fun _ => 0) _ hv hs
      (hadm.mono (GridMaps.ySigma_sub_cells (T := TT) 𝒢.S.mM n hCY (Finset.empty_subset _)))
      (fun c => by rw [norm_zero]; exact Real.exp_pos _)
    have h9 := h.2.2.2.2.2.2.2.2.1
    obtain ⟨_, _, _, _, _, h9⟩ := h9
    exact ⟨h9.2.1, h9.2.2.1⟩
  obtain ⟨ha₅, h4⟩ := hrad
  have ha₃ : 0 < a₃ := by linarith only [ha₅, h4]
  obtain ⟨c₄, κ₄, κ₅, -, -, -, hrd⟩ := exists_radius_eq (B := C₁₉ * Real.exp (16 * κp)) 𝒢.S.Lpos ha₃ (by positivity)
  subst hrd
  -- the inputs of the lift and of its image
  have hσY := (finT_liftF_sub (T := D.W.T) (σ₀ := centreSigma0 𝒢.S n mw hmw hC hmn C) (σ := Y \ C)).trans Finset.sdiff_subset
  have hσP : ((finT (liftF (centreSigma0 𝒢.S n mw hmw hC hmn C) (Y \ C)) : Finset _) : Set _) ⊆
      paramCubes (S := TT) 𝒢.S.mM n (centreYc 𝒢.S n mw hmw hC C) := by
    rw [← centreSigma0_coe 𝒢.S n mw hmw hC hmn C]
    exact fun c hc => finT_sub _ hc
  have hσY' := (finT_liftF_sub (T := D.W.T') (σ₀ := centreSigma0 𝒢'.S n mw hmw' hC' hmn' (C.image D.W.cellMap))
    (σ := Y.image D.W.cellMap \ C.image D.W.cellMap)).trans Finset.sdiff_subset
  have hσP' : ((finT (liftF (centreSigma0 𝒢'.S n mw hmw' hC' hmn' (C.image D.W.cellMap))
      (Y.image D.W.cellMap \ C.image D.W.cellMap)) : Finset _) : Set _) ⊆
      paramCubes (S := TT') 𝒢'.S.mM n (centreYc 𝒢'.S n mw hmw' hC' (C.image D.W.cellMap)) := by
    rw [← centreSigma0_coe 𝒢'.S n mw hmw' hC' hmn' (C.image D.W.cellMap)]
    exact fun c hc => finT_sub _ hc
  have ha1 := hadm.mono (GridMaps.ySigma_sub_cells (T := TT) 𝒢.S.mM n hCY hσY)
  have ha2 := WalkFamilies.Admissible.mono hadm' (GridMaps.ySigma_sub_cells (T := TT') 𝒢'.S.mM n (Finset.image_subset_image hCY) hσY')
  have ht1 := norm_restrLift_extendSig_lt _ hR0 hw
  have ht2 := norm_restrLift_extendSig_lt _ hR0 (v := w ∘ (centreLiftEquiv (G := D.W) hMM hmn hmn' D.vdvd
    D.dvd_N0 D.dvd_N0' hR.good C hCY).symm) (fun i => hw _)
  have h28 : 28 ≤ 𝒢.S.L := by rw [𝒢.L_eq]; exact D.L_ge
  have h28' : 28 ≤ 𝒢'.S.L := by rw [𝒢'.L_eq]; exact D.L_ge
  have hγ₂' : 5 * (𝒢.S.L : ℝ) ^ 4 * (𝒢.S.L : ℝ) ^ (2 * F.β) * γ = 5 * (𝒢'.S.L : ℝ) ^ 4 * (𝒢'.S.L : ℝ) ^ (2 * F.β) * γ :=
    congrArg (fun L : ℕ => 5 * (L : ℝ) ^ 4 * (L : ℝ) ^ (2 * F.β) * γ) hLL.symm
  have hrd' := congrArg (fun L => retainedLinearisingRadius L c₄ κ₄ κ₅ (C₁₉ * Real.exp (16 * κp))) hLL
  have hl1 := O.lift h28 h27 hγ hcc D.RWM hmn rfl rfl _ _ hσP U₁ _ v₁ hv hs ha1 ht1
  have hl2 := O'.lift h28' h27' hγ hcc D.RWM' hmn' hrd' hγ₂' _ _ hσP' U' _ v' hv' hs' ha2 ht2
  have hsm1 := hsmall _ (finT_liftF (sub_centreSigma0 𝒢.S n mw hmw hC hmn C (fun c hc => hR.lat c (hCY hc)) hR.lat))
  have hc₁₂ : 0 ≤ c₁₂ := le_trans (mul_nonneg (Real.exp_pos _).le
    (retainedTripleSetLayerNorm_nonneg _ _ (fun _ => zero_le_one) _)) hsm1
  have hin := liftInputs_at (G := D.W) hG wH fH w0 f0 wT fT wH' fH' w0' f0' wT' fT' c₄ κ₄ κ₅ _ a₅ O.σ.cset O.σ.bset rM g U₁ v₁
    (Quad.move U' v') A _ _ _ _ _ _ (O.pf _) hc₁₂ hσP hv hs ha1 ht1 hsm1 hl1 hl2.1
  have hsN : 2 * ((((2 * hS D.W.T + 1) ^ D.W.n : ℕ) : ℤ) * ((hS D.W.T : ℕ) : ℤ)) < (SequenceAverages.N0 D.W.T : ℤ) := by
    linarith only [hQh, h6, hP0]
  have hsN' : 2 * ((((2 * hS D.W.T + 1) ^ D.W.n : ℕ) : ℤ) * ((hS D.W.T : ℕ) : ℤ)) < (SequenceAverages.N0 D.W.T' : ℤ) := by
    linarith only [hQh, h6', hP0]
  have hsD : 2 * ((((2 * hS D.W.T + 1) ^ D.W.n : ℕ) : ℤ) * (((17 * hS D.W.S + 4 : ℕ) : ℕ) : ℤ)) < (SequenceAverages.N0 D.W.T : ℤ) := by
    linarith only [hQD, h6, hP0]
  have hsD' : 2 * ((((2 * hS D.W.T + 1) ^ D.W.n : ℕ) : ℤ) * (((17 * hS D.W.S + 4 : ℕ) : ℕ) : ℤ)) < (SequenceAverages.N0 D.W.T' : ℤ) := by
    linarith only [hQD, h6', hP0]
  have hRn : 2 * ((7 * hS D.W.S + 2 : ℕ) : ℤ) < (nn (hS D.W.S) D.W.S.mT D.W.S.k D.W.n : ℤ) := D.rows_nn.1
  have hRn' : 2 * ((7 * hS D.W.S + 2 : ℕ) : ℤ) < (nn (hS D.W.S') D.W.S'.mT D.W.S'.k D.W.n : ℤ) := D.rows_nn.2
  have hT := hW
  unfold StepGrid.WalksCorr at hT
  refine of_forall_eq_one (P := D.W.Carried _ _) fun K' hK' => ?_
  -- The body of `WalksCorr` carries its proof arguments (`O.hM`, `O.hR`, …) as the auxiliary
  -- lemmas `WalksCorr._proof_n` into which they were abstracted, while the families below carry
  -- them directly. The walk families are built from abbreviations, so at reducible or default
  -- transparency `isDefEq` unfolds them level by level instead of comparing arguments (minutes
  -- for each family). With no unfolding the two sides are compared by congruence, and the proof
  -- arguments agree by proof irrelevance.
  exact consFQ_lift_at (G := D.W) (RW := F.RW)
    (𝔔 := QGamXT (hM := D.W.hM) (hR := D.W.hR) (N := N) G F.ccube F.cE F.RX cΓ F.RW D.W.n cΓ γ
      F.β) hG
    wH fH w0 f0 wT fT wH' fH' w0' f0' wT' fT' (by with_unfolding_none exact hT.1)
    (by with_unfolding_none exact hT.2.1) (by with_unfolding_none exact hT.2.2) hMM D.vdvd
    D.dvd_N0 D.dvd_N0' hmn hmn' (D.cells_near hZ) hsmw ha₅ h4 hκ O.pf O'.pf O.σ.cset O.σ.bset O'.σ.cset O'.σ.bset
    D.bset_corr D.cset_corr hsN hsN' rM g hRn hRn' (17 * hS D.W.S + 4) le_rfl hsD hsD' U₁ v₁ hv hs U' v' hv' hs' hΦ hR.good hR.deepP
    hsmP hsmP' hR.marg11 hrowsY hadm hadm' hadmΓ A C hCY (fun _ => 1)
    K' w hw hin hK'

end Grid

end CoreLean.WilsonLoop

end
