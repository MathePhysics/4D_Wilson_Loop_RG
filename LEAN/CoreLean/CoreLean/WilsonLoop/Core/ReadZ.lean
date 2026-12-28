module

public import CoreLean.WilsonLoop.Core.RepQuadruple
public import CoreLean.PairTerms5
public import CoreLean.RemFrame

@[expose] public section

/-!
# The factors of the Jacobian of the change of variables as a part of a boundary term

Core, the proof of `thm:step-density`: the functions `𝗓_c(𝐔)` of `lem:jacobian-factor` at the configuration of a representative, on every box `Δ'_c` on which the
configuration is `e^{iB}U₀` with small forms in one gauge.

* `jacAt`: the function `𝗓_c`; `jacSys`: the systems; `exists_isReadPart_jacAt`: its values are a part.
-/

open Finset

open scoped Classical Matrix Matrix.Norms.L2Operator Topology

noncomputable section

namespace CoreLean.WilsonLoop

open Lattices SeqDom SequenceAverages SequenceIndex WalkLocal WalkBridge PartitionUnity RetainedUnit RetainedSmallField PairConcrete WalkFamilies
  MultiscaleAverages RetainedGauge RetainedVariational LatticePaths

variable {N j : ℕ} [NeZero N] {G : GaugeGroup N} (hG : G.LieInput) (S : SeqDom) (n : ℕ) {P : Type*}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

/-- **The function `𝗓_c`** of `lem:jacobian-factor` at the averages `Mⁿ(V)` on the block of `y`, for the direction `μ`. -/
def jacAt (y : Site (nn (hS S) S.mT S.k n)) (μ : Fin 4) (V : Config N (SequenceAverages.N0 S)) : ℂ :=
  JacF.zJ hG (Vq (hS S) S.mT S.k V n) y μ (hS S)

/-- The sites of the fine lattice over the box `Δ'` at `y`. -/
def jacBox (y : Site (nn (hS S) S.mT S.k n)) : Set (Site (SequenceAverages.N0 S)) := ⋃ z ∈ DeltaP y (hS S), blockN S n z

/-- **The systems of the function `𝗓_c`**: over the box the configurations are `e^{iB}U₀` with forms smaller than `c₀` in one gauge. -/
def jacSys (c₀ : ℝ) (y : Site (nn (hS S) S.mT S.k n)) (_ : ScaleForms N (SequenceAverages.N0 S)) (_ : P) (x₀ : RepArgs N (SequenceAverages.N0 S) j)
    (O : Set (RepCoords hG (SequenceAverages.N0 S) j)) : Prop :=
  ∀ z ∈ O, ∃ (Q : Set (Site (SequenceAverages.N0 S))) (U0 : Config N (SequenceAverages.N0 S)) (B : Form1 N (SequenceAverages.N0 S)) (α α₁ : ℝ),
    0 ≤ α ∧ 0 ≤ α₁ ∧ α + α₁ < c₀ ∧ SmallWith G S n Q U0 B α α₁ ∧ jacBox S n y ⊆ Q ∧
      ∀ μ x, x ∈ Q → x + unit _ μ ∈ Q → (x₀.ofCoords z).config (aC S) μ x = AverageHolo.moveC U0 B μ x

variable {S n}

/-- **The value `𝗓_c`** in a system. -/
def jacSysE (c₀ : ℝ) (y : Site (nn (hS S) S.mT S.k n)) (μ : Fin 4) (f : ScaleForms N (SequenceAverages.N0 S)) (p : P)
    (x₀ : RepArgs N (SequenceAverages.N0 S) j) (O : Set (RepCoords hG (SequenceAverages.N0 S) j)) (_ : jacSys hG S n c₀ y f p x₀ O)
    (z : RepCoords hG (SequenceAverages.N0 S) j) : ℂ := jacAt hG S n y μ ((x₀.ofCoords z).config (aC S))

variable {hG}

/-- **The functions `𝗓_c` are a part of a boundary term** (`lem:jacobian-factor`(ii), (iii), (v)). The number `c₀` depends on the half side `h` of the blocks. -/
theorem exists_isReadPart_jacAt (hGc : IsClosed G.mats) (hconn : IsConnected (G.carrier : Set GLN)) (h : ℕ) (hh : 28 ≤ 2 * h + 1) :
    ∃ c₀ : ℝ, 0 < c₀ ∧ ∀ (S : SeqDom), hS S = h → (∀ l, 4 * hS S + 4 ≤ nn (hS S) S.mT S.k l) → ∀ {n : ℕ}, n ≤ S.k → 8 * hS S + 8 ≤ nn (hS S) S.mT S.k n →
      ∀ {j : ℕ} {P : Type*} {Y W : Finset (Site (SequenceAverages.N0 S))} {Rb : Fin j → Set (Fin 4 × Site (SequenceAverages.N0 S))}
        {An : Finset (Site (SequenceAverages.N0 S))} (y : Site (nn (hS S) S.mT S.k n)) (μ : Fin 4), (∀ x ∈ jacBox S n y, x ∈ Y ∩ W) →
        IsReadPart (Y := Y) (P := P) G W Rb An (sysDat G Y W (jacSys hG S n c₀ y) (aC S)) (sysPart G Y W (jacSys hG S n c₀ y) (aC S) (jacSysE hG c₀ y μ))
          ((Module.finrank ℝ (JacReal.VR hG) : ℝ) / 3) ∧ HasSystemValues (j := j) (P := P) G Y W (jacSys hG S n c₀ y) (aC S) (jacSysE hG c₀ y μ) := by
  obtain ⟨cum, hcum, hJ⟩ := JacStmt.jacobian_factor hG hGc hconn h 1 hh one_pos
  obtain ⟨c₀, hc₀, hF⟩ := moved_frame_small G hGc (Nat.one_le_iff_ne_zero.2 (NeZero.ne N)) h (by omega) hcum
  refine ⟨c₀, hc₀, fun S hS' hlev n hn hroom8 j P Y W Rb An y μ hbox => ?_⟩
  rw [← hS'] at hJ
  have hle := AverageHolo.carrier_le_complexified G hGc hconn
  have hroom : 4 * hS S + 2 ≤ nn (hS S) S.mT S.k n := by omega
  -- the frame of the averages along the coordinates
  have key : ∀ (x₀ : RepArgs N (SequenceAverages.N0 S) j) (z : RepCoords hG (SequenceAverages.N0 S) j) (Q : Set (Site (SequenceAverages.N0 S)))
      (U0 : Config N (SequenceAverages.N0 S)) (B : Form1 N (SequenceAverages.N0 S)) (α α₁ : ℝ), 0 ≤ α → 0 ≤ α₁ → α + α₁ < c₀ → SmallWith G S n Q U0 B α α₁ →
      jacBox S n y ⊆ Q → (∀ μ x, x ∈ Q → x + unit _ μ ∈ Q → (x₀.ofCoords z).config (aC S) μ x = AverageHolo.moveC U0 B μ x) → _ :=
    fun x₀ z Q U0 B α α₁ hα hα₁ hlt hSW hQ hP =>
      hF S hS' hlev hn hα hα₁ hlt hSW (fun z => (x₀.ofCoords z).config (aC S)) z (RepArgs.analyticAt_config z) hP y μ hQ
  refine isReadPart_ofSystems hGc (Complex.ofReal_ne_zero.2 (SequenceAverages.a0_pos _).ne') (fun f p x₀ O hs hO h₀ z hz => ?_) ?_ fun f p x₀ O hs hO h₀ z hz => ?_
  · obtain ⟨Q, U0, B, α, α₁, hα, hα₁, hlt, hSW, hQ, hP⟩ := hs z hz
    obtain ⟨V, X, α', ξ, hV, hα', hξ, hle', hpl, hX, hXan, hev⟩ := key x₀ z Q U0 B α α₁ hα hα₁ hlt hSW hQ hP
    obtain ⟨-, -, -, -, han, -, -⟩ := hJ (nn (hS S) S.mT S.k n) hroom8 y μ V (X z) α' ξ hV hpl hX hα' hξ hle'
    refine (AnalyticAt.comp han hXan).congr ?_
    filter_upwards [hev] with w hw
    exact (PairTerms.zJ_congr hG hroom hw).symm
  · intro f p x O hs x' O' hs' hO hO' hb hb' z hz z' hz' u s hu hsG hr hFs hs1 hrel
    obtain ⟨Q, U0, B, α, α₁, hα, hα₁, hlt, hSW, hQ, hP⟩ := hs z hz
    obtain ⟨V, X, α', ξ, hV, hα', hξ, hle', hpl, hX, -, hev⟩ := key x z Q U0 B α α₁ hα hα₁ hlt hSW hQ hP
    have heq := hev.self_of_nhds
    obtain ⟨-, -, -, -, -, -, hv⟩ := hJ (nn (hS S) S.mT S.k n) hroom8 y μ V (X z) α' ξ hV hpl hX hα' hξ hle'
    set w' : Site (nn (hS S) S.mT S.k n) → GLN := u ∘ SFCov.ups (hS S) S.mT S.k n
    have hwG : ∀ z, w' z ∈ G.carrier := fun z => hu _
    have hZ : ∀ z ∈ DeltaP y (hS S), blockN S n z ⊆ jacBox S n y := fun z hz x hx => Set.mem_biUnion hz hx
    have h1 : ∀ ν z₁, BondBc y (hS S) μ ν z₁ → Vq (hS S) S.mT S.k ((x'.ofCoords z').config (aC S)) n ν z₁ =
        (Vq (hS S) S.mT S.k ((x.ofCoords z).config (aC S)) n).gauge w' ν z₁ := fun ν z₁ hb => by
      rw [← Vq_gauge (hS S) S.mT S.k _ u hn]
      exact Vq_local_blocks S hn hlev (Q := jacBox S n y) (fun κ x₁ h1 h2 => hrel.U (κ, x₁) (mem_bondsIn.2 ⟨hbox _ h1, hbox _ h2⟩))
        (hZ _ (inBc_deltaP hb.1)) (hZ _ (inBc_deltaP hb.2))
    have h2 : ∀ ν z₁, BondBc y (hS S) μ ν z₁ → (Vq (hS S) S.mT S.k ((x.ofCoords z).config (aC S)) n).gauge w' ν z₁ =
        AverageHolo.moveC (V.gauge w') (RelativeAverage.AdF w' (X z)) ν z₁ := fun ν z₁ hb => by
      rw [RelativeAverage.moveC_gauge]
      simp only [Config.gauge]
      rw [heq ν z₁ hb]
    have hinv := hv w' (V.gauge w') (RelativeAverage.AdF w' (X z)) α' ξ
      (fun μ z => G.carrier.mul_mem (G.carrier.mul_mem (hwG z) (hV μ z)) (G.carrier.inv_mem (hwG _)))
      (fun μ' ν' z₁ a1 a2 a3 a4 => by
        rw [plaq_gauge]
        have hU : ((w' z₁ : GLN) : Mat) ∈ Matrix.unitaryGroup (Fin N) ℂ := G.unitary _ (hwG z₁)
        have hi : ((((w' z₁)⁻¹ : GLN) : Mat)) ∈ Matrix.unitaryGroup (Fin N) ℂ := by
          rw [LatticePaths.inv_val_eq_star hU]; exact Unitary.star_mem hU
        have e : w' z₁ * plaq V μ' ν' z₁ * (w' z₁)⁻¹ = ((w' z₁)⁻¹)⁻¹ * plaq V μ' ν' z₁ * (w' z₁)⁻¹ := by rw [inv_inv]
        rw [e, BlockHolonomies.hs_conj_sub_one hi]
        exact hpl μ' ν' z₁ a1 a2 a3 a4)
      (fun ν z₁ a1 a2 => ⟨GaugeGroup.Ad_mem_lieC hG (hle (hwG z₁)) (hX ν z₁ a1 a2).1, by
        show ‖Ad (w' z₁) (X z ν z₁)‖ ≤ ξ
        rw [GaugeGroup.opNorm_Ad (hwG z₁)]
        exact (hX ν z₁ a1 a2).2⟩)
      hα' hξ hle' (fun ν z₁ _ _ => by rw [RelativeAverage.moveC_gauge]) fun z₁ _ => hwG z₁
    exact (PairTerms.zJ_congr hG hroom h1).trans ((PairTerms.zJ_congr hG hroom h2).trans (hinv.trans (PairTerms.zJ_congr hG hroom heq).symm))
  · obtain ⟨Q, U0, B, α, α₁, hα, hα₁, hlt, hSW, hQ, hP⟩ := hs z hz
    obtain ⟨V, X, α', ξ, hV, hα', hξ, hle', hpl, hX, -, hev⟩ := key x₀ z Q U0 B α α₁ hα hα₁ hlt hSW hQ hP
    obtain ⟨-, -, hb, -, -, -, -⟩ := hJ (nn (hS S) S.mT S.k n) hroom8 y μ V (X z) α' ξ hV hpl hX hα' hξ hle'
    exact (congrArg norm (PairTerms.zJ_congr hG hroom hev.self_of_nhds)).trans_le hb

end CoreLean.WilsonLoop

end
