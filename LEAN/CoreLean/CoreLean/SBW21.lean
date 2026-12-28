module

public import CoreLean.SBW20
public import CoreLean.WalkDomDiff3

@[expose] public section

/-! # `lem:scalar-block-inverse-walks`: the values of `Z_□w`

BALABAN_CORE.tex, proof of `lem:scalar-block-inverse-walks`, "terms of one cube" (l. 9933): "By
`eq:domain-difference-values` … `‖(Z_□w)(z)‖ ≤ 64c_ΣL⁸e^{4δ}B_sf²a_{j(y₁)}^{-4}e^{-¼δd(y(z), y₁)}‖ν(y₁)‖`, and `Z_□w`
vanishes on `□̃²`; at the other sites `d(y(z), y₁) ≥ M_w/L³ − 2`". For `w = G'_□g` with a local bound
`|w(z')| ≤ B_sa^□(z')²e^{-ρ'd(y^□(z'), y')}g_s` about a point `y'` within `2M_wa_j` of the centre, the block norm of
`Z_□w` at `y''` is at most `32B_se^{6ρ'}g_s e^{-(ρ'/2)(M/L³-2)}e^{-(ρ'/2)d(y'', y')}`: on the blocks within `□̃²` it
vanishes (`Zq_zero_near`), elsewhere `eq:domain-difference-values` (`Zq_bound`) gives `32B_se^{6ρ'}g_se^{-ρ'd(y'', y')}`
and `d(y'', y') ≥ M/L³ - 2` (`dF_far_cube`). The argument is that of `diff_value_of`, stopped before `G'`.
* `Zq_key`, `Zq_blk`, `Zq_val_far`, for the inverse on a set `D_c ⊆ cubeD`. -/

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace WalkFamilies

open Lattices SeqDom SmallFieldBlocks SmallFieldDecay SFBounds SequenceOperators SFBox WalkBridge PartitionUnity
  WalkLocal

variable {N : ℕ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

variable {S : SeqDom} (hM : 12 ≤ S.L ^ S.mM) (hR : 12 * S.L ≤ S.R) {q : (WalkBridge.toScales S hM hR).Idx}
  (hq : (WalkBridge.toDomains S hM hR).InD q) {e m' : ℕ} (hme : m' + 1 ≤ e) (heM : e + 1 ≤ S.mM)

/-- The local bound of `w` at the sites whose local block centre is within the weighted distance `6` of `y''`. -/
lemma Zq_key {Dc : Set (Site (SequenceAverages.N0 S))} (U : Config N (SequenceAverages.N0 S)) (g : Site (SequenceAverages.N0 S) → Mat)
    {y' : Site (SequenceAverages.N0 S)} {Bs ρ' gs : ℝ} (hBs : 0 ≤ Bs) (hgs : 0 ≤ gs) (hρ' : 0 ≤ ρ')
    (hw : ∀ z', ‖Gp' (cubeT hM hR hq hme heM).toDomSeq U (Wf (cubeT hM hR hq hme heM) U)
        Dc g z'‖ ≤
      Bs * (S.L : ℝ) ^ (2 * (cubeT hM hR hq hme heM).toDomSeq.sc z') *
        Real.exp (-(ρ' * S.dF (bc (cubeT hM hR hq hme heM).toDomSeq z') y')) * gs)
    (y'' z' : Site (SequenceAverages.N0 S)) (hd : S.dF y'' (bc (cubeT hM hR hq hme heM).toDomSeq z') ≤ 6) :
    ‖Gp' (cubeT hM hR hq hme heM).toDomSeq U (Wf (cubeT hM hR hq hme heM) U)
        Dc g z'‖ ≤
      (S.L : ℝ) ^ (2 * (cubeT hM hR hq hme heM).toDomSeq.sc z') *
        (Bs * Real.exp (6 * ρ') * Real.exp (-(ρ' * S.dF y'' y')) * gs) := by
  refine (hw z').trans ?_
  have ht := S.dF_triangle y'' (bc (cubeT hM hR hq hme heM).toDomSeq z') y'
  have hexp : Real.exp (-(ρ' * S.dF (bc (cubeT hM hR hq hme heM).toDomSeq z') y')) ≤
      Real.exp (6 * ρ') * Real.exp (-(ρ' * S.dF y'' y')) := by
    rw [← Real.exp_add]
    refine Real.exp_le_exp.2 ?_
    have := mul_le_mul_of_nonneg_left (show S.dF y'' y' ≤ 6 + S.dF (bc (cubeT hM hR hq hme heM).toDomSeq z') y' by
      linarith) hρ'
    linarith
  have hLp : (0 : ℝ) ≤ (S.L : ℝ) ^ (2 * (cubeT hM hR hq hme heM).toDomSeq.sc z') := by positivity
  calc Bs * (S.L : ℝ) ^ (2 * (cubeT hM hR hq hme heM).toDomSeq.sc z') *
        Real.exp (-(ρ' * S.dF (bc (cubeT hM hR hq hme heM).toDomSeq z') y')) * gs
      ≤ Bs * (S.L : ℝ) ^ (2 * (cubeT hM hR hq hme heM).toDomSeq.sc z') *
        (Real.exp (6 * ρ') * Real.exp (-(ρ' * S.dF y'' y'))) * gs := by gcongr
    _ = _ := by ring

include hq in
/-- **The block norm of `Z_□w`**: `≤ 32B_se^{6ρ'}g_se^{-ρ'd(y'', y')}` (`Zq_bound`). -/
lemma Zq_blk [NeZero N] (U : Config N (SequenceAverages.N0 S))
    (hU : ∀ μ x (Z : Mat), ‖Ad (U μ x) Z‖ ≤ 2 * ‖Z‖ ∧ ‖Ad (U μ x)⁻¹ Z‖ ≤ 2 * ‖Z‖)
    (hWS : ∀ y ∈ detB S.toDomSeq, ∀ x ∈ Blk S.toDomSeq ((S.toDomSeq).sc y) y, ∀ Z : Mat,
      ‖Ad (Wf S U y x) Z‖ ≤ 2 * ‖Z‖ ∧ ‖Ad (Wf S U y x)⁻¹ Z‖ ≤ 2 * ‖Z‖)
    (hWT : ∀ y ∈ detB (cubeT hM hR hq hme heM).toDomSeq,
      ∀ x ∈ Blk (cubeT hM hR hq hme heM).toDomSeq ((cubeT hM hR hq hme heM).toDomSeq.sc y) y, ∀ Z : Mat,
      ‖Ad (Wf (cubeT hM hR hq hme heM) U y x) Z‖ ≤ 2 * ‖Z‖ ∧ ‖Ad (Wf (cubeT hM hR hq hme heM) U y x)⁻¹ Z‖ ≤ 2 * ‖Z‖)
    (hdS : ∀ z, S.dF z (bc S.toDomSeq z) ≤ 2) (hdT : ∀ z, S.dF z (bc (cubeT hM hR hq hme heM).toDomSeq z) ≤ 2)
    (hdn : ∀ z μ, S.dF z (z + unit _ μ) ≤ 2 ∧ S.dF z (z - unit _ μ) ≤ 2)
    {Dc : Set (Site (SequenceAverages.N0 S))} (hDc : Dc ⊆ cubeD (S := S) hM hR hq hme heM)
    (g : Site (SequenceAverages.N0 S) → Mat) {y' : Site (SequenceAverages.N0 S)} {Bs ρ' gs : ℝ} (hBs : 0 ≤ Bs)
    (hgs : 0 ≤ gs) (hρ' : 0 ≤ ρ')
    (hw : ∀ z', ‖Gp' (cubeT hM hR hq hme heM).toDomSeq U (Wf (cubeT hM hR hq hme heM) U)
        Dc g z'‖ ≤
      Bs * (S.L : ℝ) ^ (2 * (cubeT hM hR hq hme heM).toDomSeq.sc z') *
        Real.exp (-(ρ' * S.dF (bc (cubeT hM hR hq hme heM).toDomSeq z') y')) * gs)
    (y'' : Bp S) :
    nrmB S (Zq hM hR hq hme heM U (Gp' (cubeT hM hR hq hme heM).toDomSeq U (Wf (cubeT hM hR hq hme heM) U)
        Dc g)) y'' ≤
      32 * (Bs * Real.exp (6 * ρ') * gs) * Real.exp (-(ρ' * S.dF y''.1 y')) := by
  set w := Gp' (cubeT hM hR hq hme heM).toDomSeq U (Wf (cubeT hM hR hq hme heM) U)
    Dc g with hwd
  have hww : ∀ z, z ∉ cubeD (S := S) hM hR hq hme heM → w z = 0 := fun z hz =>
    Gp'_supp (cubeT hM hR hq hme heM) U Dc g fun h => hz (hDc h)
  have hkey := Zq_key hM hR hq hme heM U g hBs hgs hρ' hw
  have hP0 : 0 ≤ Bs * Real.exp (6 * ρ') * Real.exp (-(ρ' * S.dF y''.1 y')) * gs := by positivity
  refine nrmB_le_of (by positivity) fun z hz => ?_
  have hbz : bc S.toDomSeq z = y''.1 := bc_of_mem_blk S.toDomSeq y''.2 hz
  have h := Zq_bound hM hR hq hme heM U hU hWS hWT w hww z hP0
    (fun z' hz' => hkey y''.1 z' (by
      have hb' : bc S.toDomSeq z' = y''.1 := by
        rw [hbz] at hz'; exact bc_of_mem_blk S.toDomSeq y''.2 hz'
      have h1 : S.dF y''.1 z' ≤ 2 := by rw [S.dF_comm, ← hb']; exact hdS z'
      have h2 := hdT z'
      have h3 := S.dF_triangle y''.1 z' (bc (cubeT hM hR hq hme heM).toDomSeq z')
      linarith))
    (fun z' hz' => hkey y''.1 z' (by
      have hb' : bc (cubeT hM hR hq hme heM).toDomSeq z' = bc (cubeT hM hR hq hme heM).toDomSeq z :=
        bc_of_mem_blk (cubeT hM hR hq hme heM).toDomSeq (bc_mem_detB (cubeT hM hR hq hme heM) z) hz'
      have hdz : S.dF y''.1 z ≤ 2 := by rw [S.dF_comm, ← hbz]; exact hdS z
      rw [show S.dF y''.1 (bc (cubeT hM hR hq hme heM).toDomSeq z') =
          S.dF y''.1 (bc (cubeT hM hR hq hme heM).toDomSeq z) from congrArg (S.dF y''.1) hb']
      have h2 := hdT z
      have h3 := S.dF_triangle y''.1 z (bc (cubeT hM hR hq hme heM).toDomSeq z)
      linarith))
    (fun μ => ⟨hkey y''.1 _ (by
        have hdz : S.dF y''.1 z ≤ 2 := by rw [S.dF_comm, ← hbz]; exact hdS z
        have h2 := hdT (z + unit _ μ)
        have h3 := S.dF_triangle y''.1 z (z + unit _ μ)
        have h4 := S.dF_triangle y''.1 (z + unit _ μ) (bc (cubeT hM hR hq hme heM).toDomSeq (z + unit _ μ))
        have h5 := (hdn z μ).1
        linarith),
      hkey y''.1 _ (by
        have hdz : S.dF y''.1 z ≤ 2 := by rw [S.dF_comm, ← hbz]; exact hdS z
        have h2 := hdT (z - unit _ μ)
        have h3 := S.dF_triangle y''.1 z (z - unit _ μ)
        have h4 := S.dF_triangle y''.1 (z - unit _ μ) (bc (cubeT hM hR hq hme heM).toDomSeq (z - unit _ μ))
        have h5 := (hdn z μ).2
        linarith)⟩)
  refine h.trans (le_of_eq ?_)
  ring

include hq in
/-- **The block norm of `Z_□w` with the gain of the distance**: `Z_□w` vanishes on the blocks within `□̃²`; at the
others `d(y'', y') ≥ M/L³ − 2`. -/
theorem Zq_val_far [NeZero N] (U : Config N (SequenceAverages.N0 S))
    (hU : ∀ μ x (Z : Mat), ‖Ad (U μ x) Z‖ ≤ 2 * ‖Z‖ ∧ ‖Ad (U μ x)⁻¹ Z‖ ≤ 2 * ‖Z‖)
    (hWS : ∀ y ∈ detB S.toDomSeq, ∀ x ∈ Blk S.toDomSeq ((S.toDomSeq).sc y) y, ∀ Z : Mat,
      ‖Ad (Wf S U y x) Z‖ ≤ 2 * ‖Z‖ ∧ ‖Ad (Wf S U y x)⁻¹ Z‖ ≤ 2 * ‖Z‖)
    (hWT : ∀ y ∈ detB (cubeT hM hR hq hme heM).toDomSeq,
      ∀ x ∈ Blk (cubeT hM hR hq hme heM).toDomSeq ((cubeT hM hR hq hme heM).toDomSeq.sc y) y, ∀ Z : Mat,
      ‖Ad (Wf (cubeT hM hR hq hme heM) U y x) Z‖ ≤ 2 * ‖Z‖ ∧ ‖Ad (Wf (cubeT hM hR hq hme heM) U y x)⁻¹ Z‖ ≤ 2 * ‖Z‖)
    (hdS : ∀ z, S.dF z (bc S.toDomSeq z) ≤ 2) (hdT : ∀ z, S.dF z (bc (cubeT hM hR hq hme heM).toDomSeq z) ≤ 2)
    (hdn : ∀ z μ, S.dF z (z + unit _ μ) ≤ 2 ∧ S.dF z (z - unit _ μ) ≤ 2) (hR1 : 1 ≤ S.R)
    {Dc : Set (Site (SequenceAverages.N0 S))} (hDc : Dc ⊆ cubeD (S := S) hM hR hq hme heM)
    (g : Site (SequenceAverages.N0 S) → Mat) {y' : Site (SequenceAverages.N0 S)}
    (hy'c : dist (S.ef y') (cubeC hM hR (q := q)) ≤ 2 * sM S q.1) (hy'sc : (S.toDomSeq).sc y' ≤ (q.1 : ℕ) + 1)
    {Bs ρ' gs : ℝ} (hBs : 0 ≤ Bs) (hgs : 0 ≤ gs) (hρ' : 0 ≤ ρ')
    (hw : ∀ z', ‖Gp' (cubeT hM hR hq hme heM).toDomSeq U (Wf (cubeT hM hR hq hme heM) U)
        Dc g z'‖ ≤
      Bs * (S.L : ℝ) ^ (2 * (cubeT hM hR hq hme heM).toDomSeq.sc z') *
        Real.exp (-(ρ' * S.dF (bc (cubeT hM hR hq hme heM).toDomSeq z') y')) * gs)
    (y'' : Bp S) :
    nrmB S (Zq hM hR hq hme heM U (Gp' (cubeT hM hR hq hme heM).toDomSeq U (Wf (cubeT hM hR hq hme heM) U)
        Dc g)) y'' ≤
      32 * (Bs * Real.exp (6 * ρ') * gs) * Real.exp (-(ρ' / 2 * ((S.L : ℝ) ^ S.mM / (S.L : ℝ) ^ 3 - 2))) *
        Real.exp (-(ρ' / 2 * S.dF y''.1 y')) := by
  have hdF0 : ∀ a b, 0 ≤ S.dF a b := fun a b => ENNReal.toReal_nonneg
  have hK0 : 0 ≤ 32 * (Bs * Real.exp (6 * ρ') * gs) := by positivity
  by_cases hfar : ∃ z ∈ Blk S.toDomSeq ((S.toDomSeq).sc y''.1) y''.1,
      3 * sM S q.1 < dist (S.ef z) (cubeC hM hR (q := q))
  · obtain ⟨z, hz, hzf⟩ := hfar
    have hMt := dF_far_cube hR1 (j := (q.1 : ℕ)) hy'sc hy'c y''.2 hz hzf
    have hblk := Zq_blk hM hR hq hme heM U hU hWS hWT hdS hdT hdn hDc g hBs hgs hρ' hw y''
    have hE : Real.exp (-(ρ' * S.dF y''.1 y')) ≤
        Real.exp (-(ρ' / 2 * ((S.L : ℝ) ^ S.mM / (S.L : ℝ) ^ 3 - 2))) * Real.exp (-(ρ' / 2 * S.dF y''.1 y')) := by
      rw [← Real.exp_add]
      refine Real.exp_le_exp.2 ?_
      have h1 := mul_le_mul_of_nonneg_left hMt (by linarith : (0 : ℝ) ≤ ρ' / 2)
      nlinarith [hdF0 y''.1 y']
    calc _ ≤ 32 * (Bs * Real.exp (6 * ρ') * gs) * Real.exp (-(ρ' * S.dF y''.1 y')) := hblk
      _ ≤ 32 * (Bs * Real.exp (6 * ρ') * gs) * (Real.exp (-(ρ' / 2 * ((S.L : ℝ) ^ S.mM / (S.L : ℝ) ^ 3 - 2))) *
          Real.exp (-(ρ' / 2 * S.dF y''.1 y'))) := mul_le_mul_of_nonneg_left hE hK0
      _ = _ := by ring
  · push_neg at hfar
    set w := Gp' (cubeT hM hR hq hme heM).toDomSeq U (Wf (cubeT hM hR hq hme heM) U)
      Dc g with hwd
    have h0 : nrmB S (Zq hM hR hq hme heM U w) y'' = 0 :=
      le_antisymm (nrmB_le_of le_rfl fun z hz => by
        rw [Zq_zero_near hM hR hq hme heM U w (hfar z hz), norm_zero]) (nrmB_nonneg _ _)
    rw [h0]
    positivity

end WalkFamilies
end CoreLean

end
