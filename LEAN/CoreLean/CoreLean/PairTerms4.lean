module

public import CoreLean.RemFrame
public import CoreLean.JacStmt
public import CoreLean.RemUnionCube
public import CoreLean.US8e
public import CoreLean.RemRowsGauge
public import CoreLean.UnitFormLocal
public import CoreLean.RetainedUnitLatticeInverse
public import CoreLean.RetainedAdmissibleIdentity
public import CoreLean.DT4b
public import CoreLean.WalkBlockInvConcrete
public import CoreLean.PairTerms3

@[expose] public section

/-! # `lem:pair-terms`(i): the cube of the walks at a bond and the frame of `Mⁿ(𝐔)` near it

BALABAN_CORE.tex, proof of `lem:pair-terms`, "(i)": "Let `X_c ⊂ Λ` and `(𝐔, 𝐉) ∈ 𝔓_{X_c}`, […] and let `q₁` be its
quadruple, which is admissible for `𝔔_{ΓX}` on `X_c⁻` by `lem:space-admissible`. Let `y` be a corner of `π^{M_w}_n`
nearest to `c₋`, and `□` the cube of side `2M_wa_n` with the centre `y`. […] so `□ ∈ 𝒟_n`. The cube `□̃⁹` […] lies in
`X_c⁻`. Hence the restriction of `q₁` to `□̃⁹` lies in `𝔔_{ΓX}(□, 0)`, and its pair `(𝐔, 0)` in `𝔔'_Γ(□, 0) = 𝔔_Γ(□, 0)`.
By `lem:unit-objects`, `Mⁿ(𝐔) = e^{iX}V` […], and `lem:unit-maps` applies to it at the bonds `c'` with
`Δ'_{c'} ⊂ □̃⁸`. The points of `Δ'_c` lie within `3/2 a_{n+1}` of `c₋` […]; so `Δ'_c ⊂ □̃⁸`, and the hypotheses of
`lem:jacobian-factor` […] hold at `c`."

The formalisation states this for a domain `Z` of `π_{n+1}` in `Ω_{n+1}` which contains the closed ball of the radius
`Ma_n` about `c₋` (`X_c` is such a domain) and for a bond `c ∈ 𝖼(𝒪)`.
* The cube: the first end `x₀` of the central bond `b₀(c)` lies in the box `Δ'_c` (`lbc_mem_boxR`), whose points lie
  within `2La_n` of `c₋` (`dist_box_le`: within `(3h + 1)a_n` from the centre of a block, `a_n/2` inside it, `L = 2h + 1`).
  `cube_of_ball` gives a cube `□ ∈ 𝒟` of the index `n` with `x₀ ∈ □̃⁰` and `□̃⁹` inside every set which contains the sites
  within `½Ma_n` of `x₀`; such a site lies within `½Ma_n + 2La_n < Ma_n` of `c₋`, hence in `Z`, at the distance at
  least `(½M - 2L)a_n ≥ a₀` from the complement of `Z` (`M ≥ 20L`), that is in `Z⁻` (`cube_at_bond`). The box lies
  within `2La_n + 2La_n + M_wa_n ≤ 10M_wa_n` of the centre of `□` (`M_w ≥ L`), that is in `□̃⁹` (`box_sub_enl9`).
* The smallness: `q₁ ∈ 𝔔_{ΓX}(□, 0) ⊂ 𝔔_Γ(□, 0)`, which is small on `□̃⁹` with `α + α₁ < c_Γ` (`qsmall_of_Q`).
* The frame (`zc_frame`): for a holomorphic family `P(p)` of configurations equal to the configuration of the pair at
  `p₀`, near `p₀`, `Mⁿ(P(p)) = e^{iX(p)}W` on the bonds of `B¹(c)`, with `W` a gauge field whose plaquettes in `Δ'_c` are
  at most `α'`, `X` holomorphic and at `p₀` with values in `𝔤^c` and at most `ξ` on `Δ'_c`, and `α' + ξ` at most a given
  number (`moved_frame_small`, the construction of `lem:unit-local-field` with `lem:unit-objects`); the threshold `c_Γ`
  is the number of `moved_frame_small` for `L` and that number.

The frame of `moved_frame_small` gives `Mⁿ(𝐔) = e^{iX}W` on the bonds of `B¹(c)`, the bonds which the number `𝗓_c`
reads (`zJ_congr`), and not on all the bonds of `Δ'_c`: the gauge field `W` is the average of the extension of the real
part of the cube `□̃⁹` by the identity, which is a gauge field, whereas the average of the configuration of
`lem:unit-objects` is a gauge field on the bonds of `□̃⁹` only.
* `zJ_congr`, `dist_box_le`, `cube_at_bond`, `box_sub_enl9`, `qsmall_of_Q`, `zc_frame`. -/

open Set Filter Topology
open scoped Classical Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace PairTerms

open Lattices SeqDom SequenceAverages SequenceIndex WalkLocal WalkBridge PartitionUnity RetainedUnit
  RetainedSmallField PairConcrete WalkFamilies MultiscaleAverages RetainedGauge BlockFormDirichlet

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} (hG : G.LieInput)

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

include hG in
omit [NeZero N] in
/-- **`𝗓_c` reads the configuration on the bonds of `B¹(c)`** (`qc_local`). -/
lemma zJ_congr {n : ℕ} [NeZero n] {h : ℕ} (hn : 4 * h + 2 ≤ n) {y : Site n} {μ : Fin 4} {V V' : Config N n}
    (hVV : ∀ ν z, BondBc y h μ ν z → V ν z = V' ν z) : JacF.zJ hG V y μ h = JacF.zJ hG V' y μ h := by
  unfold JacF.zJ JacF.L4q
  rw [qc_local hn hVV]

/-- **The points of the box `Δ'_c` lie within `2La_n` of `c₋`.** -/
lemma dist_box_le (S : SeqDom) {n : ℕ} (hn : n < S.k) (c : Fin 4 × Site (nn (hS S) S.mT S.k (n + 1)))
    {x : Site (SequenceAverages.N0 S)} (hx : x ∈ WalkFamilies.boxR S n c) :
    dist (S.ef x) (levelPoint S (n + 1) c.2) ≤ 2 * S.L * sp S.L S.k n := by
  obtain ⟨z, hz, hxz⟩ := Set.mem_iUnion₂.1 hx
  have h1 : dist (S.ef x) (levelPoint S n z) ≤ sp S.L S.k n / 2 := hxz
  have h2 := RetainedUnit.dist_levelPoint S hn.le z (RetainedUnit.cm (hS S) S.mT S.k n c)
  have h3 : ((Blocks.dinf z (RetainedUnit.cm (hS S) S.mT S.k n c) : ℕ) : ℝ) ≤ 3 * (hS S : ℝ) + 1 := by
    have : Blocks.dinf z (RetainedUnit.cm (hS S) S.mT S.k n c) ≤ 3 * hS S + 1 := hz
    exact_mod_cast this
  have h4 : levelPoint S n (RetainedUnit.cm (hS S) S.mT S.k n c) = levelPoint S (n + 1) c.2 :=
    RetainedGauge.levelPoint_up S hn c.2
  have hL : (S.L : ℝ) = 2 * (hS S : ℝ) + 1 := by exact_mod_cast L_eq S
  have hsp := Lattices.sp_pos (k := S.k) S.Lpos n
  have h5 : dist (levelPoint S n z) (levelPoint S (n + 1) c.2) ≤ (3 * (hS S : ℝ) + 1) * sp S.L S.k n := by
    rw [← h4, h2]
    exact mul_le_mul_of_nonneg_right h3 hsp.le
  have htri := dist_triangle (S.ef x) (levelPoint S n z) (levelPoint S (n + 1) c.2)
  have hh : (0 : ℝ) ≤ hS S := Nat.cast_nonneg _
  have e : 2 * (S.L : ℝ) * sp S.L S.k n = (4 * (hS S : ℝ) + 2) * sp S.L S.k n := by rw [hL]; ring
  rw [e]
  have h6 : (3 * (hS S : ℝ) + 1) * sp S.L S.k n + sp S.L S.k n / 2 ≤ (4 * (hS S : ℝ) + 2) * sp S.L S.k n := by
    have : (3 * (hS S : ℝ) + 1 + 1 / 2) ≤ 4 * (hS S : ℝ) + 2 := by linarith
    have h7 := mul_le_mul_of_nonneg_right this hsp.le
    have e7 : (3 * (hS S : ℝ) + 1 + 1 / 2) * sp S.L S.k n =
        (3 * (hS S : ℝ) + 1) * sp S.L S.k n + sp S.L S.k n / 2 := by ring
    linarith only [h7, e7]
  linarith

variable {hG}

namespace Setting

variable (P : Setting)

/-- `M_w = L^{m_w} ≥ L`: `12 ≤ L^{m_w}` and `L ≥ 28`. -/
lemma one_le_mw : 1 ≤ P.mw := by
  by_contra h0
  have hmw : P.mw = 0 := by omega
  have h := P.hM
  have e : (P.T).L ^ (P.T).mM = P.S.L ^ P.mw := rfl
  rw [e, hmw, pow_zero] at h
  omega

/-- `M = L^{m_M} ≥ 20L`. -/
lemma twentyL_le_M : 20 * P.S.L ≤ P.S.L ^ P.S.mM := by
  have h1 : 1 ≤ P.S.L ^ P.mw := Nat.one_le_pow _ _ P.S.Lpos
  have h2 := P.hMw
  have h3 : 20 * P.S.L ≤ (20 + 2 * P.RW) * P.S.L * P.S.L ^ P.mw := by
    calc 20 * P.S.L ≤ (20 + 2 * P.RW) * P.S.L := Nat.mul_le_mul_right _ (by omega)
      _ ≤ (20 + 2 * P.RW) * P.S.L * P.S.L ^ P.mw := Nat.le_mul_of_pos_right _ h1
  omega

/-- `m_T ≥ 2`. -/
lemma two_le_mT : 2 ≤ P.S.mT := by
  have h := P.twentyL_le_M
  have hL := P.hL
  have hmM : 2 ≤ P.S.mM := by
    by_contra h2
    interval_cases hm : P.S.mM
    · rw [pow_zero] at h; omega
    · rw [pow_one] at h; omega
  exact hmM.trans P.S.mM_le

/-- The condition on the multiscale averages, `4h + 4 ≤ nn_l`. -/
lemma hlev : ∀ l, 4 * hS P.S + 4 ≤ nn (hS P.S) P.S.mT P.S.k l :=
  nn_ge_of P.S P.S.three_le_L P.two_le_mT

end Setting

variable {P : Setting}

/-- **The cube of the walks at a bond** (see the module documentation). -/
theorem cube_at_bond (hR3 : 3 ≤ P.S.R) {Z : Set (Tor (ellT P.S.L P.S.mT))}
    (c : Fin 4 × Site (nn (hS P.S) P.S.mT P.S.k (P.n + 1))) (hc : c ∈ cO P.S P.n)
    (hball : ∀ z, dist z (levelPoint P.S (P.n + 1) c.2) ≤ gridSide P.S (P.S.L ^ P.S.mM) P.n → z ∈ Z) :
    ∃ q₀ : Cube P.T P.hM P.hR, (toDomainsDirichlet _ P.hM P.hR P.hD).InD q₀ ∧ (q₀.1 : ℕ) = P.n ∧
      LayerBump.initialFine (oldSeq P.S P.n) (lbc P.hn ⟨c, hc⟩) ∈ enl (S := P.T) q₀ 0 ∧
      enl (S := P.T) q₀ 9 ⊆ Xminus P.T Z := by
  have h22 : 22 * P.S.L ^ P.mw < P.S.L ^ P.S.mM := by
    have h1 : 1 ≤ P.S.L ^ P.mw := Nat.one_le_pow _ _ P.S.Lpos
    have h2 := P.hMw
    have hL := P.hL
    have h3 : 22 * P.S.L ^ P.mw < (20 + 2 * P.RW) * P.S.L * P.S.L ^ P.mw := by
      have : 20 * 28 ≤ (20 + 2 * P.RW) * P.S.L := Nat.mul_le_mul (by omega) hL
      have : 22 < (20 + 2 * P.RW) * P.S.L := by omega
      exact Nat.mul_lt_mul_of_pos_right this h1
    omega
  set x₀ := LayerBump.initialFine (oldSeq P.S P.n) (lbc P.hn ⟨c, hc⟩)
  have hx₀ : dist (P.S.ef x₀) (levelPoint P.S (P.n + 1) c.2) ≤ 2 * P.S.L * sp P.S.L P.S.k P.n :=
    dist_box_le P.S P.hn c (lbc_mem_boxR P.hn P.hlev ⟨c, hc⟩)
  obtain ⟨q₀, hq, hqn, hx, hsub⟩ := cube_of_ball P.mw P.hmw P.hC P.hn P.hD hR3 h22 (lbc P.hn ⟨c, hc⟩)
    (fromBO_lbOf P.hn (central_mem_bO P.S P.hn c hc)) (Xminus P.T Z) (fun y hy => by
      have hsp := Lattices.sp_pos (k := P.S.k) P.S.Lpos P.n
      have hM20 : (20 : ℝ) * P.S.L ≤ ((P.S.L ^ P.S.mM : ℕ) : ℝ) := by exact_mod_cast P.twentyL_le_M
      have hL1 : (1 : ℝ) ≤ P.S.L := by exact_mod_cast P.S.Lpos
      have ha0 : SequenceAverages.a0 P.S ≤ sp P.S.L P.S.k P.n := a0_le_sp (S := P.S) P.n
      have hgs : gridSide P.S (P.S.L ^ P.S.mM) P.n = ((P.S.L ^ P.S.mM : ℕ) : ℝ) * sp P.S.L P.S.k P.n := rfl
      have hy' : dist (P.S.ef y) (P.S.ef x₀) < ((P.S.L ^ P.S.mM : ℕ) : ℝ) * sp P.S.L P.S.k P.n / 2 := hy
      have hyc := dist_triangle (P.S.ef y) (P.S.ef x₀) (levelPoint P.S (P.n + 1) c.2)
      have hLsp : 4 * (P.S.L : ℝ) * sp P.S.L P.S.k P.n + sp P.S.L P.S.k P.n ≤
          ((P.S.L ^ P.S.mM : ℕ) : ℝ) * sp P.S.L P.S.k P.n / 2 := by
        have : 4 * (P.S.L : ℝ) + 1 ≤ ((P.S.L ^ P.S.mM : ℕ) : ℝ) / 2 := by linarith
        have h := mul_le_mul_of_nonneg_right this hsp.le
        have e1 : (4 * (P.S.L : ℝ) + 1) * sp P.S.L P.S.k P.n =
            4 * (P.S.L : ℝ) * sp P.S.L P.S.k P.n + sp P.S.L P.S.k P.n := by ring
        have e2 : ((P.S.L ^ P.S.mM : ℕ) : ℝ) / 2 * sp P.S.L P.S.k P.n =
            ((P.S.L ^ P.S.mM : ℕ) : ℝ) * sp P.S.L P.S.k P.n / 2 := by ring
        linarith only [h, e1, e2]
      have hu : 2 * (P.S.L : ℝ) * sp P.S.L P.S.k P.n = (4 * (P.S.L : ℝ) * sp P.S.L P.S.k P.n) / 2 := by ring
      have hLs0 : 0 ≤ 4 * (P.S.L : ℝ) * sp P.S.L P.S.k P.n := by positivity
      refine ⟨hball _ ?_, fun (w : Tor (ellT P.S.L P.S.mT)) hw => ?_⟩
      · show dist (P.S.ef y) (levelPoint P.S (P.n + 1) c.2) ≤ gridSide P.S (P.S.L ^ P.S.mM) P.n
        rw [hgs]
        linarith only [hy', hyc, hx₀, hLsp, hsp, hu, hLs0]
      · have hwc : ¬ dist w (levelPoint P.S (P.n + 1) c.2) ≤ gridSide P.S (P.S.L ^ P.S.mM) P.n :=
          fun h => hw (hball w h)
        rw [hgs, not_le] at hwc
        have h2 := dist_triangle w (P.S.ef y) (levelPoint P.S (P.n + 1) c.2)
        have h3 : dist w (P.S.ef y) = dist (P.S.ef y) w := dist_comm _ _
        show SequenceAverages.a0 P.S ≤ dist (P.S.ef y) w
        linarith only [hy', hyc, hx₀, hLsp, hsp, hwc, h2, h3, ha0, hu, hLs0])
  exact ⟨q₀, hq, hqn, hx, hsub⟩

/-- **The box `Δ'_c` lies in `□̃⁹`** for the cube of `cube_at_bond`. -/
theorem box_sub_enl9 (c : Fin 4 × Site (nn (hS P.S) P.S.mT P.S.k (P.n + 1))) (hc : c ∈ cO P.S P.n)
    {q₀ : Cube P.T P.hM P.hR} (hqn : (q₀.1 : ℕ) = P.n)
    (hx : LayerBump.initialFine (oldSeq P.S P.n) (lbc P.hn ⟨c, hc⟩) ∈ enl (S := P.T) q₀ 0) :
    WalkFamilies.boxR P.S P.n c ⊆ enl (S := P.T) q₀ 9 := by
  intro w hw
  set x₀ := LayerBump.initialFine (oldSeq P.S P.n) (lbc P.hn ⟨c, hc⟩)
  have hx₀ : dist (P.S.ef x₀) (levelPoint P.S (P.n + 1) c.2) ≤ 2 * P.S.L * sp P.S.L P.S.k P.n :=
    dist_box_le P.S P.hn c (lbc_mem_boxR P.hn P.hlev ⟨c, hc⟩)
  have hw₀ := dist_box_le P.S P.hn c hw
  set ctr : Tor (ellT P.S.L P.S.mT) := (cubeC (S := P.T) P.hM P.hR (q := q₀) : Tor (ellT P.T.L P.T.mT)) with hctr
  have hsM : sM P.T q₀.1 = ((P.S.L ^ P.mw : ℕ) : ℝ) * sp P.S.L P.S.k P.n := by
    unfold sM; rw [hqn]; rfl
  have hd0 : dist (P.S.ef x₀) ctr ≤ ((P.S.L ^ P.mw : ℕ) : ℝ) * sp P.S.L P.S.k P.n := by
    have h : dist (P.S.ef x₀) ctr ≤ (((0 : ℕ) : ℝ) + 1) * sM P.T q₀.1 := hx
    rw [hsM] at h
    simpa using h
  have hsp := Lattices.sp_pos (k := P.S.k) P.S.Lpos P.n
  have hLw : (P.S.L : ℝ) ≤ ((P.S.L ^ P.mw : ℕ) : ℝ) := by
    exact_mod_cast Nat.le_self_pow (by have := P.one_le_mw; omega) P.S.L
  show dist (P.S.ef w) ctr ≤ (((9 : ℕ) : ℝ) + 1) * sM P.T q₀.1
  rw [hsM]
  have h1 := dist_triangle (P.S.ef w) (levelPoint P.S (P.n + 1) c.2) ctr
  have h2 := dist_triangle (levelPoint P.S (P.n + 1) c.2) (P.S.ef x₀) ctr
  have hx₀' : dist (levelPoint P.S (P.n + 1) c.2) (P.S.ef x₀) ≤ 2 * P.S.L * sp P.S.L P.S.k P.n := by
    rw [dist_comm]; exact hx₀
  have h4 : 4 * (P.S.L : ℝ) * sp P.S.L P.S.k P.n ≤ 9 * (((P.S.L ^ P.mw : ℕ) : ℝ) * sp P.S.L P.S.k P.n) := by
    have : 4 * (P.S.L : ℝ) ≤ 9 * ((P.S.L ^ P.mw : ℕ) : ℝ) := by linarith
    have h8 := mul_le_mul_of_nonneg_right this hsp.le
    have e8 : 9 * ((P.S.L ^ P.mw : ℕ) : ℝ) * sp P.S.L P.S.k P.n =
        9 * (((P.S.L ^ P.mw : ℕ) : ℝ) * sp P.S.L P.S.k P.n) := by ring
    linarith only [h8, e8]
  have hu : 2 * (P.S.L : ℝ) * sp P.S.L P.S.k P.n = (4 * (P.S.L : ℝ) * sp P.S.L P.S.k P.n) / 2 := by ring
  have e9 : (((9 : ℕ) : ℝ) + 1) * (((P.S.L ^ P.mw : ℕ) : ℝ) * sp P.S.L P.S.k P.n) =
      10 * (((P.S.L ^ P.mw : ℕ) : ℝ) * sp P.S.L P.S.k P.n) := by push_cast; ring
  rw [e9]
  linarith only [h1, h2, hx₀', hw₀, hd0, h4, hu]

omit [NeZero N] in
/-- **`𝔔_{ΓX}(□, 0)` is small on `□̃⁹` with `α + α₁ < c_Γ`.** -/
lemma qsmall_of_Q {q₀ : Cube P.T P.hM P.hR} {Φ : Quad P.T N} (hΦ : Φ ∈ P.Q G q₀ 0) :
    Φ ∈ QSmall G P.cGam 9 q₀ := by
  have h := hΦ.1
  unfold QGam' at h
  split_ifs at h with hr
  · obtain ⟨hRW, -⟩ := hr
    have e : P.RW + 9 = 9 := by omega
    rw [e] at h
    obtain ⟨α, α₁, h0, h1, hlt, hs⟩ := h
    exact ⟨α, α₁, h0, h1, hlt.trans_le P.hcGam, hs⟩
  · unfold QGam at h
    rw [if_pos rfl] at h
    exact h.2

end PairTerms
end CoreLean
