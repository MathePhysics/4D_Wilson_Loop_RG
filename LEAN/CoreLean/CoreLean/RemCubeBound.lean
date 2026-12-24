module

public import CoreLean.RemCubeDelta
public import CoreLean.RemCubePlaq
public import CoreLean.RemPhiCube

@[expose] public section

/-! # The bound of the cube functions on the polydisc of the parameters

The proof of `lem:remainder-local`, "The parameters": "each summand costs at most `Ce^{112κ₁}r_*(a₀/a_n)⁴` … The sum over
the at most `6(2Ma_n/a₀)⁴` plaquettes is … bounded by `C'M⁴`." For a lift `σ'` of a cube `□` of the step, a quadruple
admissible on `Y(σ')`, data `𝔟 = PΛB'(gA)` and parameters on the polydisc of the radius `e^{κ₁}`, the centred cube
function `F_{σ'}(s) = Φ_□(ℋ_n(s; 𝔟)|) − Φ_□(ℋ_n(s; 0)|)` is at most `252·16(10√Nc + 10/512)(1/2560)L^{12}M⁴`:
`Φ_□` reads the field on the cells of `Y_c(□)` only (`phiBox_formP_step`), and `fBox_bound` applies with
* `𝐀₀ = ℋ_n(s; 0)`, `‖𝐀₀‖_y ≤ 1/1024` by `PFConclusions`(xi) for `γ` small;
* `Δ = ℋ_n(s; 𝔟) − ℋ_n(s; 0)`, `‖Δ‖_y ≤ (1/2560)ω^{(n − j(y) − 1)₊}`, `ω = e^{-θRM/4}`, by `cube_delta_bound` for
  `‖𝔟‖` small;
* at the first corners `x` of the plaquettes of `supp ζ_□`, a cube `q ∋ x` (`exists_inD_enl0`) with `□̃⁹` in the cells
  of `Y_c(□)` (within `11M_wa_n ≤ Ma_n/6` of `x`, `near_center_of_zeta`, `mem_stepCells_of_near`), so the quadruple is in
  `QSmall c 9 q` and `cube_plaq_small` gives the transports and the plaquettes (`cube_fun_bound`).
* `near_center_of_zeta`, `cube_fun_bound`, `cube_term_bound`. -/

open scoped Matrix.Norms.L2Operator
open Filter Topology Metric

noncomputable section

namespace CoreLean
namespace StepCubes

open Lattices SeqDom

variable (S : SeqDom)

/-- **The points within `r ≤ a/6` of a site in the support of `ζ_□` are within `⅚a` of the centre.** -/
theorem near_center_of_zeta {n : ℕ} (k : Fin 4 → Fin (stepQ S n)) (x z : Site (SequenceAverages.N0 S))
    (hζ : stepZeta S n k x ≠ 0) {r : ℝ} (hz : dist (S.ef z) (S.ef x) ≤ r) (h6 : 6 * r ≤ stepSide S n) (ν : Fin 4) :
    ‖S.ef z ν - ((stepSide S n * ((k ν : ℕ) + 1 / 2) : ℝ) : AddCircle (ellT S.L S.mT))‖ < 5 / 6 * stepSide S n := by
  have hp : 0 < ellT S.L S.mT := Fact.out
  have hs := cubeZeta_support (ellT S.L S.mT) (stepSide S n) (stepSide_pos S n) k (S.ef x) hζ ν
  set t := S.ef x ν - ((stepSide S n * ((k ν : ℕ) + 1 / 2) : ℝ) : AddCircle (ellT S.L S.mT))
  have ht : ‖t‖ < 2 / 3 * stepSide S n := by
    have e : ((rep (ellT S.L S.mT) t : ℝ) : AddCircle (ellT S.L S.mT)) = t := coe_rep _ t
    rw [← e]
    exact (norm_coe_le_abs hp _).trans_lt hs
  have hzx : ‖S.ef z ν - S.ef x ν‖ ≤ r := by
    rw [← Pi.sub_apply]
    exact (norm_le_pi_norm (S.ef z - S.ef x) ν).trans (by rw [← dist_eq_norm]; exact hz)
  calc ‖S.ef z ν - ((stepSide S n * ((k ν : ℕ) + 1 / 2) : ℝ) : AddCircle (ellT S.L S.mT))‖
      = ‖(S.ef z ν - S.ef x ν) + t‖ := by simp only [t]; congr 1; abel
    _ ≤ ‖S.ef z ν - S.ef x ν‖ + ‖t‖ := norm_add_le _ _
    _ < 5 / 6 * stepSide S n := by linarith

end StepCubes

namespace RetainedUnit

open Lattices SeqDom SequenceAverages SequenceIndex RetainedGauge RetainedVariational MultiscaleAverages
  LatticePaths RelativeAverage AxialReference WalkLocal BlockFormDirichlet PairConcrete RemainderLocal BlockPaths
  AverageHolo ParamExp WalkFamilies WalkBridge

variable {N : ℕ} [NeZero N] {G : GaugeGroup N}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

section Quad

variable (S : SeqDom) (n mw : ℕ) (hmw' : mw ≤ (oldSeq S n).mM) (hC : RetainedBaseCells (oldSeq S n) mw)

local notation "TT" => WalkFamilies.walkSeq S n mw hmw' hC

/-- **The centred cube function of a lift is bounded on the polydisc**, by `252·16(10√Nc + 10/512)(1/2560)L^{12}M⁴`,
for `γ` and the data small. -/
theorem cube_fun_bound {hM : 12 ≤ (TT).L ^ (TT).mM} {hR : 12 * (TT).L ≤ (TT).R}
    (hD : GridDirichlet (TT) hM hR (Set.univ : Set (Tor (ellT (TT).L (TT).mT)))) {RW : ℕ}
    {IH I0 IT : Type} {ωH : IH → RWalk hD RW}
    {KH : IH → Quad (TT) N → (LBond (TT) → Mat) →L[ℂ] Form1 N (SequenceAverages.N0 (TT))}
    {ω0 : I0 → RWalk hD RW}
    {K0 : I0 → Quad (TT) N → (LBond (TT) → Mat) →L[ℂ] Form1 N (SequenceAverages.N0 (TT))}
    {ωT : IT → RWalk hD RW}
    {KT : IT → Quad (TT) N → (Form2 N (SequenceAverages.N0 (TT)) × Form0 N (SequenceAverages.N0 (TT)) ×
      Form1 N (SequenceAverages.N0 (TT))) →L[ℂ] Form1 N (SequenceAverages.N0 (TT))}
    {κp β B δ θ ccube cE γ : ℝ} {RX : ℕ} {c₁₂ C₁₉ a₃ a₅ : ℝ}
    (hG : G.LieInput) (hn : n < S.k) (hL2 : 2 ≤ S.L) (hRM : 2 * S.L ≤ S.R * S.L ^ S.mM)
    (hRMT : (TT).L ≤ (TT).R * (TT).L ^ (TT).mM) (hθ : 0 < θ)
    (hr : (TT).toContSeq.r1 (1 / 4) θ ≤ (((TT).R * (TT).L ^ (TT).mM : ℕ) : ℝ)) (hC₁₉ : 0 ≤ C₁₉)
    (hN : 1 ≤ N) (hR2T : 2 * (TT).L ≤ (TT).R) (hM6 : 6 ≤ (oldSeq S n).L ^ (oldSeq S n).mM)
    (h66 : 66 * S.L ^ mw ≤ S.L ^ S.mM) (hmM1 : 1 ≤ (oldSeq S n).mM)
    (hRMo : ((oldSeq S n).L : ℝ) < (((oldSeq S n).R * (oldSeq S n).L ^ (oldSeq S n).mM : ℕ) : ℝ))
    (hRM1o : 1 ≤ (oldSeq S n).R * (oldSeq S n).L ^ (oldSeq S n).mM) {c : ℝ} (hc0 : 0 ≤ c)
    (h𝔔 : ∀ q, QXT (hM := hM) (hR := hR) (N := N) G ccube cE RX γ β q 0 ⊆ QSmall G c 9 q)
    (hcN : Real.sqrt N * (10 * c) ≤ 1 / 512) (hc4 : c ≤ 1 / 512)
    (hωL : Real.exp (-(θ / 4 * (((TT).R * (TT).L ^ (TT).mM : ℕ) : ℝ))) * ((S.L : ℝ) ^ 8) ≤ 1)
    (hγs : C₁₉ * Real.exp (112 * κp) *
      (6 * C₁₉ * Real.exp (16 * κp) * (5 * (S.L : ℝ) ^ 4 * (S.L : ℝ) ^ (2 * β) * γ)) ≤ 1 / 1024)
    (hPF : ∀ Yc, PFConclusions hG S.mM n Yc κp β B δ θ ccube cE γ RX ωH KH ω0 K0 ωT KT c₁₂ C₁₉ a₃ a₅)
    (hmn : S.mM + n ≤ (TT).mT + (TT).k)
    (k : Fin 4 → Fin (StepCubes.stepQ (oldSeq S n) n)) (σ' : Finset (stepSigma0 S n mw hmw' hC hmn k))
    (hσ' : ((finT σ' : Finset (Tor (ellT (TT).L (TT).mT))) : Set (Tor (ellT (TT).L (TT).mT))) ⊆
      paramCubes (S := TT) S.mM n (stepYc S n mw hmw' hC k))
    (cset : Finset (Fin 4 × CoarseL (hS S) S.mT S.k n)) (bset : Finset (Fin 4 × FineL (hS S) S.mT S.k n))
    (hcO : ∀ c ∈ cset, c ∈ cO S n) (hbO : ∀ b ∈ bset, b ∈ bO S n)
    (rM g : ℝ) (U : Config N (SequenceAverages.N0 (TT)))
    (v : Form1 N (SequenceAverages.N0 (TT)) × Form2 N (SequenceAverages.N0 (TT)) ×
      Form0 N (SequenceAverages.N0 (TT)) × Form1 N (SequenceAverages.N0 (TT)))
    (hv : LieCQuad G v) (hs : ∀ μ ν x, v.2.1 μ ν x = -v.2.1 ν μ x)
    (hadm : WalkFamilies.Admissible hD RW (QXT (hM := hM) (hR := hR) (N := N) G ccube cE RX γ β)
      (YSigma (S := TT) S.mM n (stepYc S n mw hmw' hC k) (finT σ' : Set (Tor (ellT (TT).L (TT).mT))))
      (Quad.move U v))
    (A : Form1 N (nn (hS S) S.mT S.k n))
    (h𝔟 : Real.exp (112 * κp) * retainedTripleSetLayerNorm (ZSigma hD S.mM n (stepYc S n mw hmw' hC k) (finT σ'))
      (fun _ => 1) (rowsOf (ZSigma hD S.mM n (stepYc S n mw hmw' hC k) (finT σ'))
        (rowsQ S n mw hmw' hC hG cset bset rM g (Quad.move U v) A)) ≤ c₁₂)
    (hnb : C₁₉ * Real.exp (112 * κp) * (4 * (TT).toContSeq.c1 (1 / 4) θ *
      retainedTripleSetLayerNorm (ZSigma hD S.mM n (stepYc S n mw hmw' hC k) (finT σ')) (fun _ => 1)
        (rowsOf (ZSigma hD S.mM n (stepYc S n mw hmw' hC k) (finT σ'))
          (rowsQ S n mw hmw' hC hG cset bset rM g (Quad.move U v) A))) ≤ 1 / 512 / 5)
    (s : stepSigma0 S n mw hmw' hC hmn k → ℂ) (hs' : ∀ i, ‖s i‖ < Real.exp κp) :
    ‖cubeFQ S n mw hmw' hC hD ωH KH ω0 K0 ωT KT a₃ a₅ hG hmn k σ' cset bset rM g (Quad.move U v) A s‖ ≤
      252 * 16 * (Real.sqrt N * (10 * c) + 10 * (1 / 512)) * (1 / 512 / 5) * (S.L : ℝ) ^ 12 *
        (S.L : ℝ) ^ (4 * S.mM) := by
  classical
  set Z := ZSigma hD S.mM n (stepYc S n mw hmw' hC k) (finT σ') with hZd
  set 𝔟 := rowsOf Z (rowsQ S n mw hmw' hC hG cset bset rM g (Quad.move U v) A) with h𝔟d
  set t := restrLift σ' s with htd
  have ht : ∀ c, ‖t c‖ < Real.exp κp := fun c => hs' _
  set ℋb := (paramField hG S.mM n (stepYc S n mw hmw' hC k) (finT σ') ωH KH ω0 K0 ωT KT a₃ a₅
    (extendParam (finT σ') t) (Quad.move U v) 𝔟).val with hℋbd
  set ℋ0 := (paramField hG S.mM n (stepYc S n mw hmw' hC k) (finT σ') ωH KH ω0 K0 ωT KT a₃ a₅
    (extendParam (finT σ') t) (Quad.move U v) 0).val with hℋ0d
  set ω := Real.exp (-(θ / 4 * (((TT).R * (TT).L ^ (TT).mM : ℕ) : ℝ))) with hωd
  -- `Φ_□` reads the field on the cells of `Y_c(□)` only
  have hdrop : cubeFQ S n mw hmw' hC hD ωH KH ω0 K0 ωT KT a₃ a₅ hG hmn k σ' cset bset rM g (Quad.move U v) A s =
      DirectAction.phiBox (StepCubes.stepZeta (oldSeq S n) n k) (Quad.move U v).U (a0 (oldSeq S n)) (ℋ0 + (ℋb - ℋ0)) -
        DirectAction.phiBox (StepCubes.stepZeta (oldSeq S n) n k) (Quad.move U v).U (a0 (oldSeq S n)) ℋ0 := by
    rw [add_sub_cancel]
    unfold cubeFQ
    exact congrArg₂ (· - ·) (StepCubes.phiBox_formP_step (oldSeq S n) hM6 k _ _ _)
      (StepCubes.phiBox_formP_step (oldSeq S n) hM6 k _ _ _)
  rw [hdrop]
  -- the sites of the old sequence have scales at most `n`
  have hsc : ∀ x : Site (SequenceAverages.N0 (oldSeq S n)), (oldSeq S n).toDomSeq.sc x ≤ n := by
    intro x
    by_contra hlt
    push_neg at hlt
    have hm : x ∈ (oldSeq S n).toDomSeq.Ω (n + 1) := ((oldSeq S n).toDomSeq.mem_iff x (n + 1)).2 hlt
    rw [mem_toDomSeq_Ω] at hm
    have e : (oldSeq S n).Ω (n + 1) = ∅ := by
      show (if n + 1 ≤ n then S.Ω (n + 1) else ∅) = ∅
      rw [if_neg (by omega)]
    rw [e] at hm
    exact hm
  -- (xi): the field at the data `0`
  obtain ⟨-, -, -, -, -, -, -, -, -, -, hxi⟩ := hPF (stepYc S n mw hmw' hC k) (finT σ') hσ' U t v hv hs hadm ht
  have hω0 : 0 < ω := Real.exp_pos _
  have hside : StepCubes.stepSide (oldSeq S n) n = ((S.L ^ S.mM : ℕ) : ℝ) * sp S.L S.k n := by
    simp only [StepCubes.stepSide]; push_cast; rfl
  have hsMn : 66 * sM (TT) n ≤ StepCubes.stepSide (oldSeq S n) n := by
    rw [hside]
    show 66 * (((S.L ^ mw : ℕ) : ℝ) * sp S.L S.k n) ≤ ((S.L ^ S.mM : ℕ) : ℝ) * sp S.L S.k n
    have h1 : (66 : ℝ) * ((S.L ^ mw : ℕ) : ℝ) ≤ ((S.L ^ S.mM : ℕ) : ℝ) := by exact_mod_cast h66
    have := Lattices.sp_pos (k := S.k) S.Lpos n
    nlinarith
  refine fBox_bound (S := oldSeq S n) hmM1 hRMo hRM1o n k hsc (Quad.move U v).U β ℋ0 (ℋb - ℋ0)
    (ρ := 1 / 512) (α := 10 * c) (η₀ := 1 / 512) (ω := ω) (by norm_num) le_rfl (by linarith) hcN (by norm_num)
    (by norm_num) hω0 hωL (fun y => ?_) (fun y => ?_) (fun x hζ μ ν _ => ?_)
  · -- (xi): the field at the data `0`
    have h : yNorm (S := TT) (Quad.move U v).U β ℋ0 y ≤ C₁₉ * Real.exp (112 * κp) *
        (6 * C₁₉ * Real.exp (16 * κp) * (5 * (S.L : ℝ) ^ 4 * (S.L : ℝ) ^ (2 * β) * γ)) := hxi y
    have h' : yNorm (S := TT) (Quad.move U v).U β ℋ0 y ≤ 1 / 512 / 2 := by linarith only [h, hγs]
    exact h'
  · -- the increment
    have h := cube_delta_bound S n mw hmw' hC hD hG hn hL2 hRM hRMT hθ hr hC₁₉ hPF hmn k σ' hσ' cset bset hcO hbO
      rM g U v hv hs hadm A h𝔟 t ht y
    have e : Real.exp (-(θ / 4 * ((((TT).R * (TT).L ^ (TT).mM : ℕ) : ℝ) *
        ((n - (TT).toDomSeq.sc y.1 - 1 : ℕ) : ℝ)))) = ω ^ (n - (TT).toDomSeq.sc y.1 - 1) := by
      rw [hωd, ← Real.exp_nat_mul]
      congr 1
      ring
    rw [e] at h
    have hpow := pow_pos hω0 (n - (TT).toDomSeq.sc y.1 - 1)
    have h' : yNorm (S := TT) (Quad.move U v).U β (ℋb - ℋ0) y ≤ 1 / 512 / 5 * ω ^ (n - (TT).toDomSeq.sc y.1 - 1) := by
      calc yNorm (S := TT) (Quad.move U v).U β (ℋb - ℋ0) y
          ≤ C₁₉ * Real.exp (112 * κp) * (4 * (TT).toContSeq.c1 (1 / 4) θ * retainedTripleSetLayerNorm Z
              (fun _ => 1) 𝔟 * ω ^ (n - (TT).toDomSeq.sc y.1 - 1)) := h
        _ = C₁₉ * Real.exp (112 * κp) * (4 * (TT).toContSeq.c1 (1 / 4) θ * retainedTripleSetLayerNorm Z
              (fun _ => 1) 𝔟) * ω ^ (n - (TT).toDomSeq.sc y.1 - 1) := by ring
        _ ≤ 1 / 512 / 5 * ω ^ (n - (TT).toDomSeq.sc y.1 - 1) := mul_le_mul_of_nonneg_right hnb hpow.le
    exact h'
  · -- the configuration at the plaquettes of the support of `ζ_□`
    obtain ⟨q, hq, hxq⟩ := exists_inD_enl0 hD x
    have hqn : (q.1 : ℕ) ≤ n := index_le_of_InD S mw hmw' hC hD q hq
    have hq9 : enl (S := TT) q 9 ⊆ YSigma (S := TT) S.mM n (stepYc S n mw hmw' hC k)
        ((finT σ' : Finset (Tor (ellT (TT).L (TT).mT))) : Set (Tor (ellT (TT).L (TT).mT))) := by
      intro z hz
      have hz' : dist ((TT).ef z) (cubeC hM hR (q := q)) ≤ (((9 : ℕ) : ℝ) + 1) * sM (TT) q.1 := hz
      have hx' : dist ((TT).ef x) (cubeC hM hR (q := q)) ≤ (((0 : ℕ) : ℝ) + 1) * sM (TT) q.1 := hxq
      have hmono : sM (TT) q.1 ≤ sM (TT) n := by
        unfold sM
        refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
        simp only [sp]
        exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by exact_mod_cast S.Lpos) hqn)
          (eta_pos (k := S.k) S.Lpos).le
      have hdzx : dist ((TT).ef z) ((TT).ef x) ≤ 11 * sM (TT) n := by
        have := dist_triangle ((TT).ef z) (cubeC hM hR (q := q)) ((TT).ef x)
        rw [dist_comm (cubeC hM hR (q := q))] at this
        push_cast at hz' hx'
        have h0 := (sM_pos (S := TT) q.1).le
        linarith
      have hnear := StepCubes.near_center_of_zeta (oldSeq S n) k x z hζ (r := 11 * sM (TT) n) hdzx
        (by linarith)
      obtain ⟨c', hc', hzc⟩ := StepCubes.mem_stepCells_of_near (oldSeq S n) n k ((TT).ef z) hnear
      show (TT).ef z ∈ stepYc S n mw hmw' hC k ∪ _
      left
      refine Set.mem_iUnion₂.2 ⟨c', hc', ?_⟩
      rw [piSide_walk S n mw hmw' hC]
      exact hzc
    have hΦq : Quad.move U v ∈ QSmall G c 9 q :=
      h𝔔 q (hadm q 0 hq (Nat.zero_le _) (by simpa using hq9))
    have h1 := cube_plaq_small hN hD hR2T hcN hc4 hq hΦq hxq μ ν
    have h2 := cube_plaq_small hN hD hR2T hcN hc4 hq hΦq hxq ν μ
    exact ⟨h1.1, h2.1, h1.2⟩


/-- **The terms of the centred cube function of a lift**: `|t_τ| ≤ F e^{-(κ₁ − 1)#τ}` with the bound `F` of
`cube_fun_bound`, on the closed polydisc of the radius `e^{κ₁}`, `κ₁ < κ_p` (`norm_term_le`). -/
theorem cube_term_bound {hM : 12 ≤ (TT).L ^ (TT).mM} {hR : 12 * (TT).L ≤ (TT).R}
    (hD : GridDirichlet (TT) hM hR (Set.univ : Set (Tor (ellT (TT).L (TT).mT)))) {RW : ℕ}
    {IH I0 IT : Type} {ωH : IH → RWalk hD RW}
    {KH : IH → Quad (TT) N → (LBond (TT) → Mat) →L[ℂ] Form1 N (SequenceAverages.N0 (TT))}
    {ω0 : I0 → RWalk hD RW}
    {K0 : I0 → Quad (TT) N → (LBond (TT) → Mat) →L[ℂ] Form1 N (SequenceAverages.N0 (TT))}
    {ωT : IT → RWalk hD RW}
    {KT : IT → Quad (TT) N → (Form2 N (SequenceAverages.N0 (TT)) × Form0 N (SequenceAverages.N0 (TT)) ×
      Form1 N (SequenceAverages.N0 (TT))) →L[ℂ] Form1 N (SequenceAverages.N0 (TT))}
    {κp β B δ θ ccube cE γ : ℝ} {RX : ℕ} {c₁₂ C₁₉ a₃ a₅ : ℝ}
    (hG : G.LieInput) (hn : n < S.k) (hL2 : 2 ≤ S.L) (hRM : 2 * S.L ≤ S.R * S.L ^ S.mM)
    (hRMT : (TT).L ≤ (TT).R * (TT).L ^ (TT).mM) (hθ : 0 < θ)
    (hr : (TT).toContSeq.r1 (1 / 4) θ ≤ (((TT).R * (TT).L ^ (TT).mM : ℕ) : ℝ)) (hC₁₉ : 0 ≤ C₁₉)
    (hN : 1 ≤ N) (hR2T : 2 * (TT).L ≤ (TT).R) (hM6 : 6 ≤ (oldSeq S n).L ^ (oldSeq S n).mM)
    (h66 : 66 * S.L ^ mw ≤ S.L ^ S.mM) (hmM1 : 1 ≤ (oldSeq S n).mM)
    (hRMo : ((oldSeq S n).L : ℝ) < (((oldSeq S n).R * (oldSeq S n).L ^ (oldSeq S n).mM : ℕ) : ℝ))
    (hRM1o : 1 ≤ (oldSeq S n).R * (oldSeq S n).L ^ (oldSeq S n).mM) {c : ℝ} (hc0 : 0 ≤ c)
    (h𝔔 : ∀ q, QXT (hM := hM) (hR := hR) (N := N) G ccube cE RX γ β q 0 ⊆ QSmall G c 9 q)
    (hcN : Real.sqrt N * (10 * c) ≤ 1 / 512) (hc4 : c ≤ 1 / 512)
    (hωL : Real.exp (-(θ / 4 * (((TT).R * (TT).L ^ (TT).mM : ℕ) : ℝ))) * ((S.L : ℝ) ^ 8) ≤ 1)
    (hγs : C₁₉ * Real.exp (112 * κp) *
      (6 * C₁₉ * Real.exp (16 * κp) * (5 * (S.L : ℝ) ^ 4 * (S.L : ℝ) ^ (2 * β) * γ)) ≤ 1 / 1024)
    (hPF : ∀ Yc, PFConclusions hG S.mM n Yc κp β B δ θ ccube cE γ RX ωH KH ω0 K0 ωT KT c₁₂ C₁₉ a₃ a₅)
    (hmn : S.mM + n ≤ (TT).mT + (TT).k)
    (k : Fin 4 → Fin (StepCubes.stepQ (oldSeq S n) n)) (σ' : Finset (stepSigma0 S n mw hmw' hC hmn k))
    (hσ' : ((finT σ' : Finset (Tor (ellT (TT).L (TT).mT))) : Set (Tor (ellT (TT).L (TT).mT))) ⊆
      paramCubes (S := TT) S.mM n (stepYc S n mw hmw' hC k))
    (cset : Finset (Fin 4 × CoarseL (hS S) S.mT S.k n)) (bset : Finset (Fin 4 × FineL (hS S) S.mT S.k n))
    (hcO : ∀ c ∈ cset, c ∈ cO S n) (hbO : ∀ b ∈ bset, b ∈ bO S n)
    (rM g : ℝ) (U : Config N (SequenceAverages.N0 (TT)))
    (v : Form1 N (SequenceAverages.N0 (TT)) × Form2 N (SequenceAverages.N0 (TT)) ×
      Form0 N (SequenceAverages.N0 (TT)) × Form1 N (SequenceAverages.N0 (TT)))
    (hv : LieCQuad G v) (hs : ∀ μ ν x, v.2.1 μ ν x = -v.2.1 ν μ x)
    (hadm : WalkFamilies.Admissible hD RW (QXT (hM := hM) (hR := hR) (N := N) G ccube cE RX γ β)
      (YSigma (S := TT) S.mM n (stepYc S n mw hmw' hC k) (finT σ' : Set (Tor (ellT (TT).L (TT).mT))))
      (Quad.move U v))
    (A : Form1 N (nn (hS S) S.mT S.k n))
    (h𝔟 : Real.exp (112 * κp) * retainedTripleSetLayerNorm (ZSigma hD S.mM n (stepYc S n mw hmw' hC k) (finT σ'))
      (fun _ => 1) (rowsOf (ZSigma hD S.mM n (stepYc S n mw hmw' hC k) (finT σ'))
        (rowsQ S n mw hmw' hC hG cset bset rM g (Quad.move U v) A)) ≤ c₁₂)
    (hnb : C₁₉ * Real.exp (112 * κp) * (4 * (TT).toContSeq.c1 (1 / 4) θ *
      retainedTripleSetLayerNorm (ZSigma hD S.mM n (stepYc S n mw hmw' hC k) (finT σ')) (fun _ => 1)
        (rowsOf (ZSigma hD S.mM n (stepYc S n mw hmw' hC k) (finT σ'))
          (rowsQ S n mw hmw' hC hG cset bset rM g (Quad.move U v) A))) ≤ 1 / 512 / 5)
    {κ₁ : ℝ} (hκ₁ : 1 ≤ κ₁) (hκ₁p : κ₁ < κp) (τ : Finset (stepSigma0 S n mw hmw' hC hmn k)) :
    ‖term (Finset.univ : Finset (stepSigma0 S n mw hmw' hC hmn k)).toList τ
        (cubeFQ S n mw hmw' hC hD ωH KH ω0 K0 ωT KT a₃ a₅ hG hmn k σ' cset bset rM g (Quad.move U v) A) 0‖ ≤
      252 * 16 * (Real.sqrt N * (10 * c) + 10 * (1 / 512)) * (1 / 512 / 5) * (S.L : ℝ) ^ 12 *
        (S.L : ℝ) ^ (4 * S.mM) * Real.exp (-(κ₁ - 1) * τ.card) := by
  have hlt : ∀ p ∈ Poly (fun _ : stepSigma0 S n mw hmw' hC hmn k => Real.exp κ₁), ∀ i, ‖p i‖ < Real.exp κp :=
    fun p hp i => (hp i).trans_lt (Real.exp_lt_exp.2 hκ₁p)
  refine norm_term_le (Finset.univ : Finset (stepSigma0 S n mw hmw' hC hmn k)).toList (Finset.nodup_toList _) hκ₁
    (ρ := fun _ => Real.exp κ₁) (fun _ _ => rfl) _
    (fun p hp => cubeFQ_analyticAt_s S n mw hmw' hC hD hG hPF hmn k σ' hσ' cset bset rM g U v hv hs hadm A h𝔟 p
      (hlt p hp))
    (fun p hp => cube_fun_bound S n mw hmw' hC hD hG hn hL2 hRM hRMT hθ hr hC₁₉ hN hR2T hM6 h66 hmM1 hRMo hRM1o hc0
      h𝔔 hcN hc4 hωL hγs hPF hmn k σ' hσ' cset bset hcO hbO rM g U v hv hs hadm A h𝔟 hnb p (hlt p hp))
    τ (fun i _ => List.mem_toFinset.2 (Finset.mem_toList.2 (Finset.mem_univ i))) 0 (fun i => by
      simp only [Pi.zero_apply, norm_zero]; exact (Real.exp_pos _).le)

end Quad

end RetainedUnit
end CoreLean
