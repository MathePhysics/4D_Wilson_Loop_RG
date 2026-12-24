module

public import CoreLean.GridLocalUnits
public import CoreLean.GridQLayer
public import CoreLean.GridLayerBonds

@[expose] public section

/-! # `Q` on the bonds of the layers under grid maps

`Qcomp_agreeP₂`: `Qcomp_agreeP` for two values of `h` known to be equal. `τ⁻¹` keeps the lattice of a scale
(`GridMap.inLat_of_map`); a bond of the layers of the second walk sequence with its initial site in `τ(X)` has the scale
`n` (`lbond_scale'`) and is the image of the bond with the preimage site (`mkBond`, `lbMap_mkBond`). -/

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace GridMaps

open Lattices WalkLocal WalkFamilies WalkBridge PartitionUnity RetainedUnit LatticePaths SmallFieldDecay
  CompressedInverse SmallFieldBlocks Blocks SequenceIndex BlockFormDirichlet.LayerBump MultiscaleAverages

variable {N : ℕ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

/-- **`Qcomp_agreeP` for two equal values of `h`.** -/
lemma Qcomp_agreeP₂ {σ : Equiv.Perm (Fin 4)} (hh hh' : ℕ) (hhh : hh' = hh) {m k m' k' : ℕ}
    (U : Config N (nn hh m k 0)) (U' : Config N (nn hh' m' k' 0)) (A : Form1 N (nn hh m k 0))
    (A' : Form1 N (nn hh' m' k' 0)) (K₀ : ℕ) (hsm : ∀ j < K₀, 2 * ((7 * hh + 2 : ℕ) : ℤ) < (nn hh m k j : ℤ))
    (hsm' : ∀ j < K₀, 2 * ((7 * hh + 2 : ℕ) : ℤ) < (nn hh' m' k' j : ℤ)) (l : ℕ) (hl : l ≤ k) (hl' : l ≤ k')
    (hlK : l ≤ K₀) (y : Site (nn hh m k l)) (y' : Site (nn hh' m' k' l)) (R : ℕ)
    (hU : AgreeP σ U U' (upN hh m k l y) (upN hh' m' k' l y') (radL hh l R))
    (hA : ∀ v : Fin 4 → ℤ, (∀ i, |v i| ≤ (radL hh l R : ℤ)) → ∀ μ,
      A' (σ μ) (ofs (upN hh' m' k' l y') (v ∘ σ.symm)) = A μ (ofs (upN hh m k l y) v))
    (hg : σ = 1 ∨ ∀ v : Fin 4 → ℤ, (∀ i, |v i| ≤ (radL hh l R : ℤ)) → LevGood hh m k U (ofs (upN hh m k l y) v) l)
    (v : Fin 4 → ℤ) (hv : ∀ i, |v i| ≤ (R : ℤ)) (κ : Fin 4) :
    Qcomp hh' m' k' (fun _ => True) (fun W => LogM (W : Mat)) U' l A' (σ κ) (ofs y' (v ∘ σ.symm)) =
      Qcomp hh m k (fun _ => True) (fun W => LogM (W : Mat)) U l A κ (ofs y v) := by
  subst hh'
  exact Qcomp_agreeP hh U U' A A' K₀ hsm hsm' l hl hl' hlK y y' R hU hA hg v hv κ

/-- **`τ⁻¹` keeps the lattice of a scale `j`**. -/
lemma GridMap.inLat_of_map {T T' : SeqDom} {n : ℕ} {X : Set (Site (SequenceAverages.N0 T))} (τ : GridMap T T' n X)
    {d j : ℕ} (hd : d = T.L ^ j) (hdM : d ∣ T.L ^ (T.mM + n + 1)) (hdN : d ∣ SequenceAverages.N0 T)
    (hdN' : d ∣ SequenceAverages.N0 T') (hL : T'.L = T.L) {x : Site (SequenceAverages.N0 T)} (hx : x ∈ X)
    (hlat : InLat T'.L j (τ.map x)) : InLat T.L j x := by
  intro ν
  have h1 := τ.val_modEq hdM hdN hdN' hx ν
  have h2 : d ∣ (τ.map x (τ.σ ν)).val := by
    have := dvd_val_of_isMul (show T'.L ^ j ∣ SequenceAverages.N0 T' by rw [hL, ← hd]; exact hdN') (hlat (τ.σ ν))
    rwa [hL, ← hd] at this
  have h3 : ((τ.map x (τ.σ ν)).val : ℤ) ≡ 0 [ZMOD d] := Int.modEq_zero_iff_dvd.2 (Int.natCast_dvd_natCast.2 h2)
  obtain ⟨s, hs⟩ := Int.modEq_zero_iff_dvd.1 (h1.symm.trans h3)
  refine ⟨s, ?_⟩
  rw [← hd, ← ZMod.natCast_zmod_val (x ν)]
  have : ((x ν).val : ℤ) = (d : ℤ) * s := hs
  exact_mod_cast congrArg (fun t : ℤ => (t : ZMod (SequenceAverages.N0 T))) this

/-- `Q` at a bond of the layers: the composite average at the level of the bond, at the site of its initial point. -/
lemma Qseq_bond (S : SeqDom) (U : Config N (SequenceAverages.N0 S)) (A : Form1 N (SequenceAverages.N0 S))
    (c : LBond S) :
    SequenceAverages.Qseq S (fun _ => True) (fun W => LogM (W : Mat)) U A c =
      Qcomp (SequenceAverages.hS S) S.mT S.k (fun _ => True) (fun W => LogM (W : Mat)) U c.1.1 A c.1.2.2
        (SequenceAverages.crd S c.1.1 (S.ef (initialFine S c))) := by
  rw [SequenceAverages.Qseq_apply, ef_initialFine]

/-- **`Q_l` vanishes where its argument vanishes on the fine box of the radius `radL_l 0`.** -/
lemma Qcomp_zero_of_box (hh : ℕ) {m k : ℕ} (U : Config N (nn hh m k 0)) (A : Form1 N (nn hh m k 0)) (K₀ : ℕ)
    (hsm : ∀ j < K₀, 2 * ((7 * hh + 2 : ℕ) : ℤ) < (nn hh m k j : ℤ)) (l : ℕ) (hl : l ≤ k) (hlK : l ≤ K₀)
    (y : Site (nn hh m k l))
    (hA : ∀ v : Fin 4 → ℤ, (∀ i, |v i| ≤ (radL hh l 0 : ℤ)) → ∀ μ, A μ (ofs (upN hh m k l y) v) = 0) (κ : Fin 4) :
    Qcomp hh m k (fun _ => True) (fun W => LogM (W : Mat)) U l A κ y = 0 := by
  have h := Qcomp_agree hh (fun _ => True) (fun W => LogM (W : Mat)) U U 0 A K₀ hsm hsm l hl hl hlK y y 0
    (fun _ _ _ => rfl) (fun v hv μ => hA v hv μ) 0 (fun i => by simp) κ
  rw [ofs_zero, map_zero] at h
  exact h

/-- **A point of `Ω_j` near a cube of `𝒟` of the level `q` has `j ≤ q + 1`**: the cube has a point outside
`Ω_{q+1}` within `M_wa_q` of its centre, and `Ω_{q+2}` keeps the distance `RMa_{q+1}` from the complement of
`Ω_{q+1}` (`eq:separation`). -/
theorem scale_le_of_near_cube (S : SeqDom) {n : ℕ} (hn : n < S.k) (mw : ℕ) (hmw : mw ≤ (oldSeq S n).mM)
    (hC : RetainedBaseCells (oldSeq S n) mw) {hM : 12 ≤ (walkSeq S n mw hmw hC).L ^ (walkSeq S n mw hmw hC).mM}
    {hR : 12 * (walkSeq S n mw hmw hC).L ≤ (walkSeq S n mw hmw hC).R}
    {ΩD : Set (Tor (ellT (walkSeq S n mw hmw hC).L (walkSeq S n mw hmw hC).mT))}
    (hD : GridDirichlet (walkSeq S n mw hmw hC) hM hR ΩD) (q : Cube (walkSeq S n mw hmw hC) hM hR)
    (hq : (toDomainsDirichlet _ hM hR hD).InD q)
    {p : Tor (ellT (walkSeq S n mw hmw hC).L (walkSeq S n mw hmw hC).mT)} {j : ℕ}
    (hpj : p ∈ (walkSeq S n mw hmw hC).Ω j)
    (hd : dist p (cubeC (S := walkSeq S n mw hmw hC) hM hR (q := q)) + sM (walkSeq S n mw hmw hC) q.1 <
      ((S.R * S.L ^ S.mM : ℕ) : ℝ) * sp S.L S.k ((q.1 : ℕ) + 1)) :
    j ≤ (q.1 : ℕ) + 1 := by
  have hWC := isWalkCube_of_InD hM hR (inD_of_inDdir (walkSeq S n mw hmw hC) hM hR hD hq)
  obtain ⟨G₀, -, hGc, -, hGn⟩ := hWC.cellb
  by_contra hlt
  push Not at hlt
  have hjn : j ≤ n := by
    by_contra hgt
    push Not at hgt
    have e : (walkSeq S n mw hmw hC).Ω j = ∅ := by
      show (oldSeq S n).Ω j = ∅
      exact oldSeq_Ω_gt S hgt
    rw [e] at hpj
    exact hpj
  obtain ⟨p0, hp0c, hp0n⟩ := Set.not_subset.1 hGn
  have hp0n' : p0 ∉ S.Ω ((q.1 : ℕ) + 1) := by
    intro h
    apply hp0n
    show p0 ∈ (oldSeq S n).Ω ((q.1 : ℕ) + 1)
    rw [oldSeq_Ω_le S (by omega)]
    exact h
  have hpS : p ∈ S.Ω ((q.1 : ℕ) + 2) := by
    have h : p ∈ (oldSeq S n).Ω j := hpj
    rw [oldSeq_Ω_le S hjn] at h
    exact S.Ω_anti (by omega) h
  have hs := S.sep ((q.1 : ℕ) + 1) (by omega) (by omega) ⟨p0, hp0n'⟩ ⟨p, hpS⟩
  have hsd := setDist_le (A := (S.Ω ((q.1 : ℕ) + 1))ᶜ) (B := S.Ω ((q.1 : ℕ) + 1 + 1)) hp0n' hpS
  have hp0d : @dist (Tor (ellT S.L S.mT)) _ p0 (cubeC (S := (walkSeq S n mw hmw hC)) hM hR (q := q)) ≤ sM (walkSeq S n mw hmw hC) q.1 :=
    Metric.mem_closedBall.1 (hGc hp0c)
  have htri := dist_triangle (α := Tor (ellT S.L S.mT)) p0 (cubeC (S := (walkSeq S n mw hmw hC)) hM hR (q := q)) p
  have hc := dist_comm (α := Tor (ellT S.L S.mT)) (cubeC (S := (walkSeq S n mw hmw hC)) hM hR (q := q)) p
  have hsd' : setDist (S.Ω ((q.1 : ℕ) + 1))ᶜ (S.Ω ((q.1 : ℕ) + 1 + 1)) ≤ @dist (Tor (ellT S.L S.mT)) _ p0 p := hsd
  have hd' : @dist (Tor (ellT S.L S.mT)) _ p (cubeC (S := (walkSeq S n mw hmw hC)) hM hR (q := q)) + sM (walkSeq S n mw hmw hC) q.1 <
      ((S.R * S.L ^ S.mM : ℕ) : ℝ) * sp S.L S.k ((q.1 : ℕ) + 1) := hd
  linarith

/-- The norm of a step of the lattice of the scale `j` is at most `a_j`. -/
lemma norm_step_le (T : SeqDom) (j : ℕ) (μ : Fin 4) : ‖step T j μ‖ ≤ sp T.L T.k j := by
  have hs := (sp_pos (k := T.k) T.Lpos j).le
  refine (pi_norm_le_iff_of_nonneg hs).2 fun ν => ?_
  unfold step
  split_ifs
  · exact (Lattices.norm_coe_le _).trans (le_of_eq (abs_of_nonneg hs))
  · rw [norm_zero]; exact hs

/-- **The sites of the averaging box of a bond of the scale `j` with an end in `Ω_j` have scales at least `j - 1`** (any step setting with
`80L^{m_w+1} ≤ L^{m_M}`, `m_w ≥ 1`): the end lies within `5L^{j+1}a₀` of the site, against the separation
`dist(Ω_{j-1}ᶜ, Ω_j) > RMa_{j-1}`. -/
theorem box_scale_of_end (S : SeqDom) {n : ℕ} (hn : n < S.k) (mw : ℕ) (hmw : mw ≤ (oldSeq S n).mM)
    (hC : RetainedBaseCells (oldSeq S n) mw) (hMw : 80 * S.L ^ (mw + 1) ≤ S.L ^ S.mM) (hmw1 : 1 ≤ mw)
    {j : ℕ} (hjn : j ≤ n) {x₀ : Site (SequenceAverages.N0 (walkSeq S n mw hmw hC))} {μ : Fin 4}
    (hΩ : (walkSeq S n mw hmw hC).ef x₀ ∈ (walkSeq S n mw hmw hC).Ω j ∨
      (walkSeq S n mw hmw hC).ef x₀ + step (walkSeq S n mw hmw hC) j μ ∈ (walkSeq S n mw hmw hC).Ω j) {v : Fin 4 → ℤ}
    (hv : ∀ i, |v i| ≤ ((radL (SequenceAverages.hS (walkSeq S n mw hmw hC)) j 0 : ℕ) : ℤ)) :
    j ≤ (walkSeq S n mw hmw hC).toDomSeq.sc (ofs x₀ v) + 1 := by
  have heta := eta_pos (k := S.k) S.Lpos
  -- the radius of the averaging box
  have hrad : radL (SequenceAverages.hS (walkSeq S n mw hmw hC)) j 0 ≤ 4 * S.L ^ (j + 1) := by
    have h1 := radL_le (SequenceAverages.hS (walkSeq S n mw hmw hC)) (by have := SequenceAverages.L_eq (walkSeq S n mw hmw hC); have := (walkSeq S n mw hmw hC).three_le_L; omega) j 0
    have hL := SequenceAverages.L_eq (walkSeq S n mw hmw hC)
    have hLT : (walkSeq S n mw hmw hC).L = S.L := rfl
    rw [← hL, hLT] at h1
    have h7 : 0 + 7 * SequenceAverages.hS (walkSeq S n mw hmw hC) + 2 ≤ 4 * S.L := by rw [← hLT, hL]; omega
    calc radL (SequenceAverages.hS (walkSeq S n mw hmw hC)) j 0 ≤ S.L ^ j * (0 + 7 * SequenceAverages.hS (walkSeq S n mw hmw hC) + 2) := h1
      _ ≤ S.L ^ j * (4 * S.L) := Nat.mul_le_mul_left _ h7
      _ = 4 * S.L ^ (j + 1) := by ring
  have heT : eta (walkSeq S n mw hmw hC).L (walkSeq S n mw hmw hC).k = eta S.L S.k := rfl
  -- the distance from `z` to the initial site
  have hdz : dist ((walkSeq S n mw hmw hC).ef (ofs x₀ v)) ((walkSeq S n mw hmw hC).ef x₀) ≤ ((4 * S.L ^ (j + 1) : ℕ) : ℝ) * eta S.L S.k := by
    rw [dist_ef_eq]
    have h1 := dinf_ofs_le x₀ hv
    have h2 : (Blocks.dinf (ofs x₀ v) x₀ : ℝ) ≤ ((4 * S.L ^ (j + 1) : ℕ) : ℝ) := by
      exact_mod_cast h1.trans hrad
    exact mul_le_mul_of_nonneg_right h2 heta.le
  -- an end of the bond in `Ω_j`, within `a_j` of the initial site
  have hspj : sp S.L S.k j = ((S.L ^ j : ℕ) : ℝ) * eta S.L S.k := by unfold sp; push_cast; ring
  obtain ⟨e, he, hed⟩ : ∃ e, e ∈ (walkSeq S n mw hmw hC).Ω j ∧
      dist e ((walkSeq S n mw hmw hC).ef x₀) ≤ ((S.L ^ j : ℕ) : ℝ) * eta S.L S.k := by
    have hs0 : (0 : ℝ) ≤ ((S.L ^ j : ℕ) : ℝ) * eta S.L S.k := by positivity
    rcases hΩ with h | h
    · exact ⟨_, h, by rw [dist_self]; exact hs0⟩
    · refine ⟨_, h, ?_⟩
      rw [dist_eq_norm, add_sub_cancel_left, ← hspj]
      exact norm_step_le (walkSeq S n mw hmw hC) j μ
  have hze : dist ((walkSeq S n mw hmw hC).ef (ofs x₀ v)) e ≤ ((5 * S.L ^ (j + 1) : ℕ) : ℝ) * eta S.L S.k := by
    have h1 := dist_triangle ((walkSeq S n mw hmw hC).ef (ofs x₀ v)) ((walkSeq S n mw hmw hC).ef x₀) e
    rw [dist_comm ((walkSeq S n mw hmw hC).ef x₀) e] at h1
    have h2 : ((S.L ^ j : ℕ) : ℝ) ≤ ((S.L ^ (j + 1) : ℕ) : ℝ) := by
      exact_mod_cast Nat.pow_le_pow_right S.Lpos (Nat.le_succ j)
    have h3 : ((S.L ^ j : ℕ) : ℝ) * eta S.L S.k ≤ ((S.L ^ (j + 1) : ℕ) : ℝ) * eta S.L S.k :=
      mul_le_mul_of_nonneg_right h2 heta.le
    push_cast at hdz h3 hed ⊢
    linarith
  have heS : e ∈ S.Ω j := by
    have h : e ∈ (oldSeq S n).Ω j := he
    rwa [oldSeq_Ω_le S hjn] at h
  set z := ofs x₀ v
  by_contra hlt
  push Not at hlt
  have hz' : S.ef z ∉ S.Ω (j - 1) := by
    intro h
    have hzT : z ∈ (walkSeq S n mw hmw hC).toDomSeq.Ω (j - 1) := by
      show (walkSeq S n mw hmw hC).ef z ∈ (oldSeq S n).Ω (j - 1)
      rw [oldSeq_Ω_le S (by omega)]
      exact h
    have := ((walkSeq S n mw hmw hC).toDomSeq.mem_iff z (j - 1)).1 hzT
    omega
  have heS' : e ∈ S.Ω (j - 1 + 1) := by rwa [show j - 1 + 1 = j by omega]
  have hs := S.sep (j - 1) (by omega) (by omega) ⟨_, hz'⟩ ⟨e, heS'⟩
  have hsd := setDist_le (A := (S.Ω (j - 1))ᶜ) (B := S.Ω (j - 1 + 1)) hz' heS'
  have hze' : @dist (Tor (ellT S.L S.mT)) _ (S.ef z) e ≤ ((5 * S.L ^ (j + 1) : ℕ) : ℝ) * eta S.L S.k := hze
  have hnat : 5 * S.L ^ (j + 1) ≤ S.R * S.L ^ S.mM * S.L ^ (j - 1) := by
    have h1 : S.L ^ (j + 1) ≤ S.L ^ (mw + 1) * S.L ^ (j - 1) := by
      rw [← pow_add]
      exact Nat.pow_le_pow_right S.Lpos (by omega)
    have h2 : 80 * S.L ^ (mw + 1) * S.L ^ (j - 1) ≤ S.L ^ S.mM * S.L ^ (j - 1) := Nat.mul_le_mul_right _ hMw
    have h3 : S.L ^ S.mM * S.L ^ (j - 1) ≤ S.R * S.L ^ S.mM * S.L ^ (j - 1) := by
      rw [mul_assoc]; exact Nat.le_mul_of_pos_left _ (by have := S.one_le_R; omega)
    have h4 : 80 * S.L ^ (mw + 1) * S.L ^ (j - 1) = 80 * (S.L ^ (mw + 1) * S.L ^ (j - 1)) := mul_assoc _ _ _
    omega
  have hreal : ((5 * S.L ^ (j + 1) : ℕ) : ℝ) * eta S.L S.k ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ) * sp S.L S.k (j - 1) := by
    have e1 : ((S.R * S.L ^ S.mM : ℕ) : ℝ) * sp S.L S.k (j - 1) =
        ((S.R * S.L ^ S.mM * S.L ^ (j - 1) : ℕ) : ℝ) * eta S.L S.k := by
      unfold sp; push_cast; ring
    rw [e1]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hnat) heta.le
  linarith only [hs, hsd, hze', hreal]

/-- `box_scale_of_end` for the bonds of the layers. -/
theorem lbond_box_scale (S : SeqDom) {n : ℕ} (hn : n < S.k) (mw : ℕ) (hmw : mw ≤ (oldSeq S n).mM)
    (hC : RetainedBaseCells (oldSeq S n) mw) (hMw : 80 * S.L ^ (mw + 1) ≤ S.L ^ S.mM) (hmw1 : 1 ≤ mw)
    (c : LBond (walkSeq S n mw hmw hC)) {v : Fin 4 → ℤ}
    (hv : ∀ i, |v i| ≤ ((radL (SequenceAverages.hS (walkSeq S n mw hmw hC)) c.1.1 0 : ℕ) : ℤ)) :
    c.1.1 ≤ (walkSeq S n mw hmw hC).toDomSeq.sc (ofs (initialFine (walkSeq S n mw hmw hC) c) v) + 1 := by
  have hjn : c.1.1 ≤ n := by
    obtain ⟨-, -, hΩ, -, -⟩ := c.property
    by_contra hgt
    push Not at hgt
    have e : (walkSeq S n mw hmw hC).Ω c.1.1 = ∅ := by
      show (oldSeq S n).Ω _ = _
      exact oldSeq_Ω_gt S hgt
    rw [e] at hΩ
    rcases hΩ with h | h <;> exact absurd h (Set.notMem_empty _)
  refine box_scale_of_end S hn mw hmw hC hMw hmw1 hjn (μ := c.1.2.2) ?_ hv
  rw [ef_initialFine]
  exact c.property.2.2.1

/-- **A bond of the layers whose averaging box meets `□̃⁰` of a cube of `𝒟` of the level `q` has a scale at most
`q + 1`** (any step setting with `80L^{m_w+1} ≤ L^{m_M}`, `R ≥ 4`, `m_w ≥ 2`): an end `e` of the bond lies in `Ω_j` within
`5L^{j+1}a₀` of the met site `z`, whose scale is at most `q + 1`. For `j ≥ q + 3`, `z ∉ Ω_{j-1}`, against the separation
`dist(Ω_{j-1}ᶜ, Ω_j) > RMa_{j-1}`; for `j = q + 2`, `scale_le_of_near_cube` at `e`. -/
theorem lbond_reach_scale_le_gen {N : ℕ} (S : SeqDom) {n : ℕ} (hn : n < S.k) (mw : ℕ) (hmw : mw ≤ (oldSeq S n).mM)
    (hC : RetainedBaseCells (oldSeq S n) mw) {hM : 12 ≤ (walkSeq S n mw hmw hC).L ^ (walkSeq S n mw hmw hC).mM}
    {hR : 12 * (walkSeq S n mw hmw hC).L ≤ (walkSeq S n mw hmw hC).R}
    {ΩD : Set (Tor (ellT (walkSeq S n mw hmw hC).L (walkSeq S n mw hmw hC).mT))}
    (hD : GridDirichlet (walkSeq S n mw hmw hC) hM hR ΩD) (q : Cube (walkSeq S n mw hmw hC) hM hR)
    (hq : (toDomainsDirichlet _ hM hR hD).InD q) (hMw : 80 * S.L ^ (mw + 1) ≤ S.L ^ S.mM) (hR4 : 4 ≤ S.R)
    (hmw2 : 2 ≤ mw) (c : LBond (walkSeq S n mw hmw hC)) {z : Site (SequenceAverages.N0 (walkSeq S n mw hmw hC))}
    (hz : z ∈ enl q 0) {v : Fin 4 → ℤ}
    (hv : ∀ i, |v i| ≤ ((radL (SequenceAverages.hS (walkSeq S n mw hmw hC)) c.1.1 0 : ℕ) : ℤ))
    (hzv : z = ofs (initialFine (walkSeq S n mw hmw hC) c) v) : c.1.1 ≤ (q.1 : ℕ) + 1 := by
  have heta := eta_pos (k := S.k) S.Lpos
  have hR2 : 2 * (walkSeq S n mw hmw hC).L ≤ (walkSeq S n mw hmw hC).R := by omega
  have hscz := (scale_of_enl0 hD hq hR2 hz).2
  have hjn : c.1.1 ≤ n := by
    obtain ⟨-, -, hΩ, -, -⟩ := c.property
    by_contra hgt
    push Not at hgt
    have e : (walkSeq S n mw hmw hC).Ω c.1.1 = ∅ := by
      show (oldSeq S n).Ω _ = _
      exact oldSeq_Ω_gt S hgt
    rw [e] at hΩ
    rcases hΩ with h | h <;> exact absurd h (Set.notMem_empty _)
  have hmM : mw ≤ S.mM := hmw
  have hL3 := S.three_le_L
  set j := c.1.1 with hj
  -- the radius of the averaging box
  have hrad : radL (SequenceAverages.hS (walkSeq S n mw hmw hC)) j 0 ≤ 4 * S.L ^ (j + 1) := by
    have h1 := radL_le (SequenceAverages.hS (walkSeq S n mw hmw hC)) (by have := SequenceAverages.L_eq (walkSeq S n mw hmw hC); have := (walkSeq S n mw hmw hC).three_le_L; omega) j 0
    have hL := SequenceAverages.L_eq (walkSeq S n mw hmw hC)
    have hLT : (walkSeq S n mw hmw hC).L = S.L := rfl
    rw [← hL, hLT] at h1
    have h7 : 0 + 7 * SequenceAverages.hS (walkSeq S n mw hmw hC) + 2 ≤ 4 * S.L := by rw [← hLT, hL]; omega
    calc radL (SequenceAverages.hS (walkSeq S n mw hmw hC)) j 0 ≤ S.L ^ j * (0 + 7 * SequenceAverages.hS (walkSeq S n mw hmw hC) + 2) := h1
      _ ≤ S.L ^ j * (4 * S.L) := Nat.mul_le_mul_left _ h7
      _ = 4 * S.L ^ (j + 1) := by ring
  have heT : eta (walkSeq S n mw hmw hC).L (walkSeq S n mw hmw hC).k = eta S.L S.k := rfl
  -- the distance from `z` to the initial site
  have hdz : dist ((walkSeq S n mw hmw hC).ef z) ((walkSeq S n mw hmw hC).ef (initialFine (walkSeq S n mw hmw hC) c)) ≤ ((4 * S.L ^ (j + 1) : ℕ) : ℝ) * eta S.L S.k := by
    rw [dist_ef_eq, hzv]
    have h1 := dinf_ofs_le (initialFine (walkSeq S n mw hmw hC) c) hv
    have h2 : (Blocks.dinf (ofs (initialFine (walkSeq S n mw hmw hC) c) v) (initialFine (walkSeq S n mw hmw hC) c) : ℝ) ≤ ((4 * S.L ^ (j + 1) : ℕ) : ℝ) := by
      exact_mod_cast h1.trans hrad
    exact mul_le_mul_of_nonneg_right h2 heta.le
  -- an end of the bond in `Ω_j`, within `a_j` of the initial site
  have hspj : sp S.L S.k j = ((S.L ^ j : ℕ) : ℝ) * eta S.L S.k := by unfold sp; push_cast; ring
  obtain ⟨e, he, hed⟩ : ∃ e, e ∈ (walkSeq S n mw hmw hC).Ω j ∧
      dist e ((walkSeq S n mw hmw hC).ef (initialFine (walkSeq S n mw hmw hC) c)) ≤ ((S.L ^ j : ℕ) : ℝ) * eta S.L S.k := by
    obtain ⟨-, -, hΩ, -, -⟩ := c.property
    rw [ef_initialFine]
    have hs0 : (0 : ℝ) ≤ ((S.L ^ j : ℕ) : ℝ) * eta S.L S.k := by positivity
    rcases hΩ with h | h
    · exact ⟨_, h, by rw [dist_self]; exact hs0⟩
    · refine ⟨_, h, ?_⟩
      rw [dist_eq_norm, add_sub_cancel_left, ← hspj]
      exact norm_step_le (walkSeq S n mw hmw hC) j c.1.2.2
  have hze : dist ((walkSeq S n mw hmw hC).ef z) e ≤ ((5 * S.L ^ (j + 1) : ℕ) : ℝ) * eta S.L S.k := by
    have h1 := dist_triangle ((walkSeq S n mw hmw hC).ef z) ((walkSeq S n mw hmw hC).ef (initialFine (walkSeq S n mw hmw hC) c)) e
    rw [dist_comm ((walkSeq S n mw hmw hC).ef (initialFine (walkSeq S n mw hmw hC) c)) e] at h1
    have h2 : ((S.L ^ j : ℕ) : ℝ) ≤ ((S.L ^ (j + 1) : ℕ) : ℝ) := by
      exact_mod_cast Nat.pow_le_pow_right S.Lpos (Nat.le_succ j)
    have h3 : ((S.L ^ j : ℕ) : ℝ) * eta S.L S.k ≤ ((S.L ^ (j + 1) : ℕ) : ℝ) * eta S.L S.k :=
      mul_le_mul_of_nonneg_right h2 heta.le
    push_cast at hdz h3 hed ⊢
    linarith
  by_contra hlt
  push Not at hlt
  rcases Nat.lt_or_ge ((q.1 : ℕ) + 2) j with h3 | h2
  · -- `j ≥ q + 3`: `lbond_box_scale`
    have h1 := lbond_box_scale S hn mw hmw hC hMw (by omega) c hv
    rw [← hzv] at h1
    omega
  · -- `j = q + 2`: `scale_le_of_near_cube` at the end `e`
    have hj2 : j = (q.1 : ℕ) + 2 := by omega
    have hzc : dist ((walkSeq S n mw hmw hC).ef z) (cubeC hM hR (q := q)) ≤ (((0 : ℕ) : ℝ) + 1) * sM (walkSeq S n mw hmw hC) q.1 := hz
    have hsM : sM (walkSeq S n mw hmw hC) q.1 = ((S.L ^ (mw + (q.1 : ℕ)) : ℕ) : ℝ) * eta S.L S.k := by
      show ((S.L ^ mw : ℕ) : ℝ) * sp S.L S.k q.1 = _
      unfold sp; push_cast; ring
    have hnat : 2 * S.L ^ (mw + (q.1 : ℕ)) + 5 * S.L ^ (j + 1) <
        S.R * S.L ^ S.mM * S.L ^ ((q.1 : ℕ) + 1) := by
      rw [hj2]
      have hA : S.L ^ ((q.1 : ℕ) + 2 + 1) ≤ S.L * S.L ^ (mw + (q.1 : ℕ)) := by
        rw [← pow_succ']; exact Nat.pow_le_pow_right S.Lpos (by omega)
      have hB : S.L * S.L ^ (mw + (q.1 : ℕ)) ≤ S.L ^ (mw + 1) * S.L ^ ((q.1 : ℕ) + 1) := by
        rw [← pow_succ', ← pow_add]; exact Nat.pow_le_pow_right S.Lpos (by omega)
      have hC : 80 * S.L ^ (mw + 1) * S.L ^ ((q.1 : ℕ) + 1) ≤ S.L ^ S.mM * S.L ^ ((q.1 : ℕ) + 1) :=
        Nat.mul_le_mul_right _ hMw
      have hD : S.L ^ (mw + (q.1 : ℕ)) ≤ S.L * S.L ^ (mw + (q.1 : ℕ)) :=
        Nat.le_mul_of_pos_left _ S.Lpos
      have hE : S.L ^ S.mM * S.L ^ ((q.1 : ℕ) + 1) ≤
          S.R * S.L ^ S.mM * S.L ^ ((q.1 : ℕ) + 1) := by
        rw [mul_assoc]; exact Nat.le_mul_of_pos_left _ (by omega)
      have hC' : 80 * (S.L ^ (mw + 1) * S.L ^ ((q.1 : ℕ) + 1)) ≤ S.L ^ S.mM * S.L ^ ((q.1 : ℕ) + 1) := by
        rw [← mul_assoc]; exact hC
      have hX : 0 < S.L ^ (mw + 1) * S.L ^ ((q.1 : ℕ) + 1) := Nat.mul_pos (pow_pos S.Lpos _) (pow_pos S.Lpos _)
      omega
    have hreal : ((2 * S.L ^ (mw + (q.1 : ℕ)) + 5 * S.L ^ (j + 1) : ℕ) : ℝ) * eta S.L S.k <
        ((S.R * S.L ^ S.mM : ℕ) : ℝ) * sp S.L S.k ((q.1 : ℕ) + 1) := by
      have e1 : ((S.R * S.L ^ S.mM : ℕ) : ℝ) * sp S.L S.k ((q.1 : ℕ) + 1) =
          ((S.R * S.L ^ S.mM * S.L ^ ((q.1 : ℕ) + 1) : ℕ) : ℝ) * eta S.L S.k := by
        unfold sp; push_cast; ring
      rw [e1]
      exact mul_lt_mul_of_pos_right (by exact_mod_cast hnat) heta
    have t1 := dist_triangle e ((walkSeq S n mw hmw hC).ef z) (cubeC hM hR (q := q))
    have t2 := dist_comm e ((walkSeq S n mw hmw hC).ef z)
    have hd : dist e (cubeC hM hR (q := q)) + sM (walkSeq S n mw hmw hC) q.1 <
        ((S.R * S.L ^ S.mM : ℕ) : ℝ) * sp S.L S.k ((q.1 : ℕ) + 1) := by
      rw [hsM] at hzc ⊢
      have e2 : ((2 * S.L ^ (mw + (q.1 : ℕ)) + 5 * S.L ^ (j + 1) : ℕ) : ℝ) * eta S.L S.k =
          2 * (((S.L ^ (mw + (q.1 : ℕ)) : ℕ) : ℝ) * eta S.L S.k) +
            ((5 * S.L ^ (j + 1) : ℕ) : ℝ) * eta S.L S.k := by push_cast; ring
      have e3 : (((0 : ℕ) : ℝ) + 1) * (((S.L ^ (mw + (q.1 : ℕ)) : ℕ) : ℝ) * eta S.L S.k) =
          ((S.L ^ (mw + (q.1 : ℕ)) : ℕ) : ℝ) * eta S.L S.k := by push_cast; ring
      rw [e2] at hreal
      rw [e3] at hzc
      linarith
    have h := scale_le_of_near_cube S hn mw hmw hC hD q hq he hd
    omega


namespace WGrid

variable (G : WGrid)

/-- **In the region of the step, a bond of the layers of `T'` with its initial site in `τ(X)` has the scale `n`.** -/
lemma lbond_scale' (hO : G.InRegion) (c' : LBond G.T') {w : Site (SequenceAverages.N0 G.T)} (hw : w ∈ G.X)
    (he : initialFine G.T' c' = G.τ.map w) : c'.1.1 = G.n := by
  obtain ⟨-, -, hΩ, hn1, -⟩ := c'.property
  have hy : c'.1.2.1 ∈ G.S'.Ω (G.n + 1) := by
    have h := (G.hOcorr _ hw).2 (hO _ hw)
    have e : G.S'.ef (initialFine G.T' c') = c'.1.2.1 := ef_initialFine G.T' c'
    rw [he] at e
    rwa [e] at h
  by_contra hne
  rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
  · apply hn1
    have e : G.T'.Ω (c'.1.1 + 1) = G.S'.Ω (c'.1.1 + 1) := by
      show (walkSeq G.S' G.n G.mw G.hmw' G.hC').Ω _ = _
      rw [walkSeq_Ω, oldSeq_Ω_le G.S' (by omega)]
    rw [e]
    exact G.S'.Ω_anti (by omega) hy
  · have e : G.T'.Ω c'.1.1 = ∅ := by
      show (walkSeq G.S' G.n G.mw G.hmw' G.hC').Ω _ = _
      rw [walkSeq_Ω, oldSeq_Ω_gt G.S' hgt]
      rfl
    rw [e] at hΩ
    rcases hΩ with h | h <;> exact absurd h (Set.notMem_empty _)

/-- **The preimage of a bond of the layers of `T'`** whose initial site is the image of `w ∈ X`: `(j, w, σ⁻¹(μ))`. -/
def mkBond (c' : LBond G.T') {w : Site (SequenceAverages.N0 G.T)} (hw : w ∈ G.X)
    (he : initialFine G.T' c' = G.τ.map w) : LBond G.T :=
  ⟨(c'.1.1, G.T.ef w, G.τ.σ.symm c'.1.2.2), G.hlb' c' w hw he⟩

lemma initialFine_mkBond (c' : LBond G.T') {w : Site (SequenceAverages.N0 G.T)} (hw : w ∈ G.X)
    (he : initialFine G.T' c' = G.τ.map w) : initialFine G.T (G.mkBond c' hw he) = w :=
  SequenceAverages.crd_zero_emb G.T w

/-- **A bond of the layers of `T'` with its initial site `τ(w)`, `w ∈ X`, is the image of its preimage.** -/
lemma lbMap_mkBond (c' : LBond G.T') {w : Site (SequenceAverages.N0 G.T)} (hw : w ∈ G.X)
    (he : initialFine G.T' c' = G.τ.map w) :
    G.lbMap (G.mkBond c' hw he) (by rw [G.initialFine_mkBond]; exact hw) = c' := by
  refine Subtype.ext (Prod.ext rfl (Prod.ext ?_ (G.τ.σ.apply_symm_apply c'.1.2.2)))
  show G.T'.ef (G.τ.map (initialFine G.T (G.mkBond c' hw he))) = c'.1.2.1
  rw [G.initialFine_mkBond, ← he]
  exact ef_initialFine G.T' c'

/-- The boxes of a radius `r` around the sites within `a` of the centre of a cube with `CubeOK`, for `a + r ≤ ρ_B`. -/
lemma box_gen {U : Config N (SequenceAverages.N0 G.T)} {U' : Config N (SequenceAverages.N0 G.T')}
    {q : Cube G.T G.hM G.hR} (hq : G.CubeOK U U' q) {z : Site (SequenceAverages.N0 G.T)} {a r : ℤ}
    (hz : ∀ i, |(z i - ciSite q i).valMinAbs| ≤ a) (har : a + r ≤ (G.ρB q.1 : ℤ)) :
    ∀ w : Fin 4 → ℤ, (∀ i, |w i| ≤ r) → ofs z w ∈ G.X ∧ G.τ.CorrAt U U' (ofs z w) := by
  obtain ⟨-, -, -, -, -, hbig⟩ := hq
  intro w hw
  have e : ofs z w = ofs (ciSite q) ((fun μ => (z μ - ciSite q μ).valMinAbs) + w) := by
    conv_lhs => rw [ofs_vma (ciSite q) z]
    rw [ofs_ofs]
  rw [e]
  refine hbig _ fun i => ?_
  rw [Pi.add_apply]
  have h1 := hz i
  have h2 := hw i
  exact (abs_add_le _ _).trans (by omega)

/-- The levels up to `n` are large against the radius `7h + 2`. -/
lemma lev_small_gen (L hh mT k mw n j : ℕ) (hL : L = 2 * hh + 1) (h4 : 4 * L ≤ L ^ mw)
    (hN : 40 * L ^ (mw + n) < 2 * L ^ (mT + k)) (hk : n + 1 ≤ k) (hj : j < n + 1) :
    2 * ((7 * hh + 2 : ℕ) : ℤ) < (nn hh mT k j : ℤ) := by
  have hLpos : 0 < L := by omega
  have hnn : nn hh mT k j = 2 * L ^ (mT + (k - j)) := by unfold nn; rw [← hL]
  have hsplit : L ^ (mT + k) = L ^ (mT + (k - j)) * L ^ j := by
    rw [← pow_add]; congr 1; omega
  have h20 : 20 * L ^ mw * L ^ j < L ^ (mT + (k - j)) * L ^ j := by
    have : L ^ mw * L ^ j ≤ L ^ (mw + n) := by
      rw [← pow_add]; exact Nat.pow_le_pow_right hLpos (by omega)
    rw [hsplit] at hN
    nlinarith
  have h20' : 20 * L ^ mw < L ^ (mT + (k - j)) := lt_of_mul_lt_mul_right h20 (Nat.zero_le _)
  have h7 : 7 * hh + 2 ≤ 4 * L := by omega
  rw [hnn]
  have : 7 * hh + 2 < L ^ (mT + (k - j)) := by omega
  push_cast
  have : ((7 * hh + 2 : ℕ) : ℤ) < ((L ^ (mT + (k - j)) : ℕ) : ℤ) := by exact_mod_cast this
  push_cast at this
  linarith

lemma lev_small (j : ℕ) (hj : j < G.n + 1) :
    2 * ((7 * SequenceAverages.hS G.T + 2 : ℕ) : ℤ) < (nn (SequenceAverages.hS G.T) G.T.mT G.T.k j : ℤ) := by
  have hN : 40 * G.S.L ^ (G.mw + G.n) < 2 * G.S.L ^ (G.T.mT + G.T.k) := by
    have := G.hsm40
    rwa [SequenceAverages.N0_eq] at this
  exact lev_small_gen G.S.L _ G.T.mT G.T.k G.mw G.n j (SequenceAverages.L_eq G.T) G.four_L_le hN G.hjk hj

/-- `h` of the two walk sequences. -/
lemma hS_eq : SequenceAverages.hS G.T' = SequenceAverages.hS G.T := by
  show (G.S'.L - 1) / 2 = (G.S.L - 1) / 2
  rw [G.hL]

lemma lev_small' (j : ℕ) (hj : j < G.n + 1) :
    2 * ((7 * SequenceAverages.hS G.T + 2 : ℕ) : ℤ) < (nn (SequenceAverages.hS G.T') G.T'.mT G.T'.k j : ℤ) := by
  have e : G.T'.L = G.S.L := G.hL
  have hN : 40 * G.T'.L ^ (G.mw + G.n) < 2 * G.T'.L ^ (G.T'.mT + G.T'.k) := by
    have h := G.hsm40'
    rw [SequenceAverages.N0_eq] at h
    rw [e] at h ⊢
    exact h
  have h4 : 4 * G.T'.L ≤ G.T'.L ^ G.mw := by rw [e]; exact G.four_L_le
  have hk : G.n + 1 ≤ G.T'.k := by have := G.hjk; show G.n + 1 ≤ G.S'.k; rw [G.hk]; exact this
  rw [← G.hS_eq]
  exact lev_small_gen G.T'.L _ G.T'.mT G.T'.k G.mw G.n j (SequenceAverages.L_eq G.T') h4 hN hk hj

end WGrid

namespace WGrid

variable (G : WGrid)

/-- `radL` at the scales up to `j + 1` is at most `4L^{m_w+j}`. -/
lemma radL_le_Pq {j l : ℕ} (hl : l ≤ j + 1) :
    radL (SequenceAverages.hS G.T) l 0 ≤ 4 * G.S.L ^ (G.mw + j) := by
  have h1 := radL_le _ G.hS_pos l 0
  have hL := SequenceAverages.L_eq G.T
  have h4 := G.four_L_le
  have hLT : G.T.L = G.S.L := rfl
  rw [← hL, hLT] at h1
  have h7 : 0 + 7 * SequenceAverages.hS G.T + 2 ≤ 4 * G.S.L := by rw [← hLT, hL]; omega
  have hmw2 : 2 ≤ G.mw := by have h := G.heM; have h' : G.e + 1 ≤ G.mw := h; have := G.hme; omega
  calc radL (SequenceAverages.hS G.T) l 0 ≤ G.S.L ^ l * (0 + 7 * SequenceAverages.hS G.T + 2) := h1
    _ ≤ G.S.L ^ (j + 1) * (4 * G.S.L) := Nat.mul_le_mul (Nat.pow_le_pow_right G.S.Lpos hl) h7
    _ = 4 * G.S.L ^ (j + 2) := by ring
    _ ≤ 4 * G.S.L ^ (G.mw + j) := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right G.S.Lpos (by omega))

/-- **The averages are good on the boxes about a cube with `CubeOK`**, for permuted directions, if the boxes which they read lie in
the box of the radius `ρ_B` about the cube. -/
lemma box_good {U : Config N (SequenceAverages.N0 G.T)} {U' : Config N (SequenceAverages.N0 G.T')}
    {q : Cube G.T G.hM G.hR} (hq : G.CubeOK U U' q) {z : Site (SequenceAverages.N0 G.T)} {a r ρ : ℤ}
    (hz : ∀ i, |(z i - ciSite q i).valMinAbs| ≤ a) (hρ0 : 0 ≤ ρ) (har : a + r + ρ ≤ (G.ρB q.1 : ℤ)) (hσ : ¬G.τ.σ = 1) {J : ℕ}
    (hρ : ∀ l < J, (radL (SequenceAverages.hS G.T) l (4 * SequenceAverages.hS G.T + 1) : ℤ) ≤ ρ)
    {w : Fin 4 → ℤ} (hw : ∀ i, |w i| ≤ r) (hJ : J ≤ G.T.toDomSeq.sc (ofs z w) + 1) : SGood G.T U (ofs z w) J :=
  (((G.box_gen hq hz (by linarith only [har, hρ0]) w hw).2.2).resolve_left hσ).sgood hJ fun l hl v hv => by
    rw [ofs_ofs]
    refine (G.box_gen hq hz (r := r + ρ) (by linarith only [har]) _ fun i => ?_).1
    have h1 := abs_add_le (w i) (v i)
    have h2 := hw i
    have h3 := hv i
    have h4 := hρ l hl
    rw [Pi.add_apply]
    linarith only [h1, h2, h3, h4]

/-- The boxes which the averages of the levels up to `j` read have radii at most `L^{m_w+j}` (`M_w ≥ L⁴`). -/
lemma radL_read_le {j l : ℕ} (hl : l < j + 1) :
    ((radL (SequenceAverages.hS G.T) l (4 * SequenceAverages.hS G.T + 1) : ℕ) : ℤ) ≤ ((G.S.L ^ (G.mw + j) : ℕ) : ℤ) := by
  have h1 := radL_le _ G.hS_pos l (4 * SequenceAverages.hS G.T + 1)
  have hL := SequenceAverages.L_eq G.T
  have hLT : G.T.L = G.S.L := rfl
  rw [← hL, hLT] at h1
  have h7 : 4 * SequenceAverages.hS G.T + 1 + 7 * SequenceAverages.hS G.T + 2 ≤ 9 * G.S.L := by rw [← hLT, hL]; omega
  have hm4 := G.hmw4
  have hL3 := G.S.three_le_L
  have h9 : 9 * G.S.L ≤ G.S.L ^ 3 := by
    have h2 : 3 * 3 ≤ G.S.L * G.S.L := Nat.mul_le_mul hL3 hL3
    calc 9 * G.S.L ≤ G.S.L * G.S.L * G.S.L := Nat.mul_le_mul_right _ h2
      _ = G.S.L ^ 3 := by ring
  have e : G.S.L ^ l * G.S.L ^ 3 = G.S.L ^ (l + 3) := (pow_add _ _ _).symm
  exact_mod_cast h1.trans ((Nat.mul_le_mul_left _ (h7.trans h9)).trans (e.le.trans
    (Nat.pow_le_pow_right G.S.Lpos (by omega))))

/-- The boxes about a bond of the level `c ≤ j + 1` and the boxes which the averages of the levels below `c` read have together
radii at most `L^{m_w+j}` (`M_w ≥ L⁴`). -/
lemma radL_read_add {j c l : ℕ} (hc : c ≤ j + 1) (hl : l < c) :
    ((radL (SequenceAverages.hS G.T) l (4 * SequenceAverages.hS G.T + 1) : ℕ) : ℤ) +
      ((radL (SequenceAverages.hS G.T) c 0 : ℕ) : ℤ) ≤ ((G.S.L ^ (G.mw + j) : ℕ) : ℤ) := by
  have h1 := (radL_mono₂ (SequenceAverages.hS G.T) (Nat.le_of_lt_succ (hl.trans_le hc)) le_rfl).trans
    (radL_le _ G.hS_pos j (4 * SequenceAverages.hS G.T + 1))
  have h2 := (radL_mono₂ (SequenceAverages.hS G.T) hc le_rfl).trans (radL_le _ G.hS_pos (j + 1) 0)
  have hL := SequenceAverages.L_eq G.T
  have hLT : G.T.L = G.S.L := rfl
  rw [← hL, hLT] at h1 h2
  have h5 : 4 * SequenceAverages.hS G.T + 1 + 7 * SequenceAverages.hS G.T + 2 ≤ 6 * G.S.L := by rw [← hLT, hL]; omega
  have h7 : 0 + 7 * SequenceAverages.hS G.T + 2 ≤ 4 * G.S.L := by rw [← hLT, hL]; omega
  have hm4 := G.hmw4
  have hL3 := G.S.three_le_L
  have k1 := h1.trans (Nat.mul_le_mul_left _ h5)
  have k2 := h2.trans (Nat.mul_le_mul_left _ h7)
  have h3 : 9 * (G.S.L * G.S.L) ≤ G.S.L * G.S.L * (G.S.L * G.S.L) := Nat.mul_le_mul_right _ (Nat.mul_le_mul hL3 hL3)
  have h4 : 3 * G.S.L ≤ G.S.L * G.S.L := Nat.mul_le_mul_right _ hL3
  have h6 : 6 * G.S.L + 4 * (G.S.L * G.S.L) ≤ G.S.L * G.S.L * (G.S.L * G.S.L) := by omega
  have h8 : G.S.L ^ j * (6 * G.S.L) + G.S.L ^ (j + 1) * (4 * G.S.L) ≤ G.S.L ^ (G.mw + j) := by
    calc G.S.L ^ j * (6 * G.S.L) + G.S.L ^ (j + 1) * (4 * G.S.L)
        = G.S.L ^ j * (6 * G.S.L + 4 * (G.S.L * G.S.L)) := by ring
      _ ≤ G.S.L ^ j * (G.S.L * G.S.L * (G.S.L * G.S.L)) := Nat.mul_le_mul_left _ h6
      _ = G.S.L ^ (4 + j) := by ring
      _ ≤ _ := Nat.pow_le_pow_right G.S.Lpos (by omega)
  exact_mod_cast (Nat.add_le_add k1 k2).trans h8

/-- `radL` at the scales up to `j + 1` is at most `L^{m_w+j}` (`M_w ≥ L⁴`). -/
lemma radL_le_Pq1 {j l : ℕ} (hl : l ≤ j + 1) :
    radL (SequenceAverages.hS G.T) l 0 ≤ G.S.L ^ (G.mw + j) := by
  have h1 := radL_le _ G.hS_pos l 0
  have hL := SequenceAverages.L_eq G.T
  have hLT : G.T.L = G.S.L := rfl
  rw [← hL, hLT] at h1
  have h7 : 0 + 7 * SequenceAverages.hS G.T + 2 ≤ 4 * G.S.L := by rw [← hLT, hL]; omega
  have hm4 := G.hmw4
  have hL3 := G.S.three_le_L
  have h4L : 4 * G.S.L * G.S.L ^ (j + 1) ≤ G.S.L ^ (G.mw + j) := by
    have e : G.S.L ^ (G.mw + j) = G.S.L ^ (G.mw - 2) * G.S.L * G.S.L ^ (j + 1) := by
      rw [← pow_succ, ← pow_add]; congr 1; omega
    rw [e]
    have : 4 ≤ G.S.L ^ (G.mw - 2) := by
      calc 4 ≤ 3 ^ 2 := by norm_num
        _ ≤ G.S.L ^ 2 := Nat.pow_le_pow_left hL3 2
        _ ≤ G.S.L ^ (G.mw - 2) := Nat.pow_le_pow_right G.S.Lpos (by omega)
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ this)
  calc radL (SequenceAverages.hS G.T) l 0 ≤ G.S.L ^ l * (0 + 7 * SequenceAverages.hS G.T + 2) := h1
    _ ≤ G.S.L ^ (j + 1) * (4 * G.S.L) := Nat.mul_le_mul (Nat.pow_le_pow_right G.S.Lpos hl) h7
    _ = 4 * G.S.L * G.S.L ^ (j + 1) := by ring
    _ ≤ G.S.L ^ (G.mw + j) := h4L

/-- **A bond of the layers whose initial site lies within `2L^{m_w+q}` of the centre of a cube of the level `q` with
`CubeOK` has a scale at most `q + 1`**: an end of the bond lies in `Ω_j` (at the initial site, or at the next site at
the distance `a_j ≤ L^{m_w+q}a₀` when `j = q + 2`), and `scale_le_of_near_cube`. -/
lemma lbond_scale_near {U : Config N (SequenceAverages.N0 G.T)} {U' : Config N (SequenceAverages.N0 G.T')}
    {q : Cube G.T G.hM G.hR} (hq : G.CubeOK U U' q) (c : LBond G.T)
    (hnear : ∀ i, |(initialFine G.T c i - ciSite q i).valMinAbs| ≤ 2 * ((G.S.L ^ (G.mw + (q.1 : ℕ)) : ℕ) : ℤ)) :
    c.1.1 ≤ (q.1 : ℕ) + 1 := by
  have hqn := hq.2.2.1
  have heta := eta_pos (k := G.S.k) G.S.Lpos
  have hd0 := dist_cubeC_le_of_vma q hnear
  have hey : G.T.ef (initialFine G.T c) = c.1.2.1 := ef_initialFine G.T c
  rw [hey] at hd0
  have heT : eta G.T.L G.T.k = eta G.S.L G.S.k := rfl
  have hcast : ((2 * ((G.S.L ^ (G.mw + (q.1 : ℕ)) : ℕ) : ℤ) : ℤ) : ℝ) =
      2 * ((G.S.L ^ (G.mw + (q.1 : ℕ)) : ℕ) : ℝ) := by push_cast; ring
  rw [heT, hcast] at hd0
  have hmw2 : 2 ≤ G.mw := by have h := G.heM; have h' : G.e + 1 ≤ G.mw := h; have := G.hme; omega
  -- the separation dominates the distances in play
  have hP : ((G.S.L ^ (G.mw + (q.1 : ℕ)) : ℕ) : ℝ) * eta G.S.L G.S.k = sM G.T q.1 := by
    show _ = ((G.S.L ^ G.mw : ℕ) : ℝ) * sp G.S.L G.S.k q.1
    unfold sp; push_cast; ring
  have hsep : ∀ A : ℝ, A ≤ 4 * sM G.T q.1 + eta G.S.L G.S.k →
      A + sM G.T q.1 < ((G.S.R * G.S.L ^ G.S.mM : ℕ) : ℝ) * sp G.S.L G.S.k ((q.1 : ℕ) + 1) := by
    intro A hA
    have hR4 : (4 : ℝ) ≤ G.S.R := by exact_mod_cast G.hR4
    have hmM : G.mw ≤ G.S.mM := G.hmw
    have hL3 : (3 : ℝ) ≤ G.S.L := by exact_mod_cast G.S.three_le_L
    have hpow : ((G.S.L ^ G.mw : ℕ) : ℝ) ≤ ((G.S.L ^ G.S.mM : ℕ) : ℝ) := by
      exact_mod_cast Nat.pow_le_pow_right G.S.Lpos hmM
    have hsM : sM G.T q.1 = ((G.S.L ^ G.mw : ℕ) : ℝ) * sp G.S.L G.S.k q.1 := rfl
    have hsp1 : sp G.S.L G.S.k ((q.1 : ℕ) + 1) = G.S.L * sp G.S.L G.S.k q.1 := by unfold sp; ring
    have hsp0 := sp_pos (k := G.S.k) G.S.Lpos (q.1 : ℕ)
    have hM1 : (1 : ℝ) ≤ ((G.S.L ^ G.mw : ℕ) : ℝ) := by exact_mod_cast Nat.one_le_pow _ _ G.S.Lpos
    have heta_le : eta G.S.L G.S.k ≤ sM G.T q.1 := by
      rw [hsM]
      have : eta G.S.L G.S.k ≤ sp G.S.L G.S.k q.1 := by
        unfold sp
        have : (1 : ℝ) ≤ (G.S.L : ℝ) ^ (q.1 : ℕ) := one_le_pow₀ (by linarith)
        nlinarith
      nlinarith
    rw [hsp1]
    push_cast
    have h1 : 6 * sM G.T q.1 < (G.S.R : ℝ) * ((G.S.L : ℝ) ^ G.S.mM) * (G.S.L * sp G.S.L G.S.k q.1) := by
      rw [hsM]; push_cast at hpow ⊢
      have hsM0 : 0 < (G.S.L : ℝ) ^ G.mw * sp G.S.L G.S.k q.1 := by positivity
      have a1 : (4 : ℝ) * (G.S.L : ℝ) ^ G.mw ≤ (G.S.R : ℝ) * (G.S.L : ℝ) ^ G.S.mM :=
        mul_le_mul hR4 hpow (by positivity) (by positivity)
      have a2 : (4 * (G.S.L : ℝ) ^ G.mw) * (3 * sp G.S.L G.S.k q.1) ≤
          ((G.S.R : ℝ) * (G.S.L : ℝ) ^ G.S.mM) * (G.S.L * sp G.S.L G.S.k q.1) :=
        mul_le_mul a1 (mul_le_mul_of_nonneg_right hL3 hsp0.le) (by positivity) (by positivity)
      linarith
    linarith
  obtain ⟨-, -, hΩ, -, -⟩ := c.property
  rcases hΩ with hy | hy
  · refine scale_le_of_near_cube G.S G.hn G.mw G.hmw G.hC G.hD q hq.1 hy (hsep _ ?_)
    have hsM0 : 0 ≤ sM G.T q.1 := (WalkLocal.sM_pos _).le
    have e : (2 * ((G.S.L ^ (G.mw + (q.1 : ℕ)) : ℕ) : ℝ) + 1 / 2) * eta G.S.L G.S.k =
        2 * (((G.S.L ^ (G.mw + (q.1 : ℕ)) : ℕ) : ℝ) * eta G.S.L G.S.k) + eta G.S.L G.S.k / 2 := by ring
    rw [e, hP] at hd0
    linarith
  · by_contra hlt
    push Not at hlt
    -- the scale is at most `q + 2`
    have hsc0 := G.sc_near_le hq fun i => (hnear i).trans (by have := G.hρB3 _ hqn; omega)
    have hRM : 2 * (G.T.L : ℝ) ≤ ((G.T.R * G.T.L ^ G.T.mM : ℕ) : ℝ) := by
      have hR := G.hR
      have h1 : 1 ≤ G.T.L ^ G.T.mM := Nat.one_le_pow _ _ G.T.Lpos
      have : 2 * G.T.L ≤ G.T.R * G.T.L ^ G.T.mM := by nlinarith
      exact_mod_cast this
    have hls := (layer_scale hRM c).2
    have hj2 : c.1.1 = (q.1 : ℕ) + 2 := by
      have : c.scale = c.1.1 := rfl
      omega
    -- the next site of the bond is near the cube as well
    have hstep : sp G.S.L G.S.k c.1.1 ≤ sM G.T q.1 := by
      rw [hj2, ← hP]
      unfold sp
      have : (G.S.L : ℝ) ^ ((q.1 : ℕ) + 2) ≤ ((G.S.L ^ (G.mw + (q.1 : ℕ)) : ℕ) : ℝ) := by
        push_cast; exact pow_le_pow_right₀ (by exact_mod_cast G.S.Lpos) (by omega)
      nlinarith
    have hns : ‖step G.T c.1.1 c.1.2.2‖ ≤ sp G.T.L G.T.k c.1.1 := norm_step_le G.T c.1.1 c.1.2.2
    have hspT : sp G.T.L G.T.k c.1.1 = sp G.S.L G.S.k c.1.1 := rfl
    rw [hspT] at hns
    have hdist : dist (c.1.2.1 + step G.T c.1.1 c.1.2.2) (cubeC G.hM G.hR (q := q)) ≤
        dist c.1.2.1 (cubeC G.hM G.hR (q := q)) + sp G.S.L G.S.k c.1.1 := by
      have e1 : c.1.2.1 + step G.T c.1.1 c.1.2.2 - cubeC G.hM G.hR (q := q) =
          (c.1.2.1 - cubeC G.hM G.hR (q := q)) + step G.T c.1.1 c.1.2.2 := by abel
      rw [dist_eq_norm, dist_eq_norm, e1]
      have := norm_add_le (c.1.2.1 - cubeC G.hM G.hR (q := q)) (step G.T c.1.1 c.1.2.2)
      linarith
    have hsM0 : 0 ≤ sM G.T q.1 := (WalkLocal.sM_pos _).le
    have e : (2 * ((G.S.L ^ (G.mw + (q.1 : ℕ)) : ℕ) : ℝ) + 1 / 2) * eta G.S.L G.S.k =
        2 * (((G.S.L ^ (G.mw + (q.1 : ℕ)) : ℕ) : ℝ) * eta G.S.L G.S.k) + eta G.S.L G.S.k / 2 := by ring
    rw [e, hP] at hd0
    have hA : dist (c.1.2.1 + step G.T c.1.1 c.1.2.2) (cubeC G.hM G.hR (q := q)) ≤
        4 * sM G.T q.1 + eta G.S.L G.S.k := by linarith
    have h := scale_le_of_near_cube G.S G.hn G.mw G.hmw G.hC G.hD q hq.1 hy (hsep _ hA)
    omega

/-- **A bond of the layers whose averaging box meets `□̃⁰` of a cube with `CubeOK` has a scale at most one above its
level** (`lbond_reach_scale_le_gen`). -/
lemma lbond_reach_scale_le {U : Config N (SequenceAverages.N0 G.T)} {U' : Config N (SequenceAverages.N0 G.T')}
    {q : Cube G.T G.hM G.hR} (hq : G.CubeOK U U' q) (c : LBond G.T) {z : Site (SequenceAverages.N0 G.T)}
    (hz : z ∈ enl q 0) {v : Fin 4 → ℤ} (hv : ∀ i, |v i| ≤ ((radL (SequenceAverages.hS G.T) c.1.1 0 : ℕ) : ℤ))
    (hzv : z = ofs (initialFine G.T c) v) : c.1.1 ≤ (q.1 : ℕ) + 1 :=
  lbond_reach_scale_le_gen (N := N) G.S G.hn G.mw G.hmw G.hC G.hD q hq.1 G.hMw G.hR4
    (by have h := G.heM; have h' : G.e + 1 ≤ G.mw := h; have := G.hme; omega) c hz hv hzv

/-- **`Q` at the image of a bond of the layers near a cube with `CubeOK`**: for a bond whose initial site lies within
`5L^{m_w+j}` of the centre, `j` the level of the cube, and whose scale is at most `j + 1`, `Q` of the transported `1`-form at the image bond is `Q` of the form at the bond. -/
theorem Q_near [NeZero N] {U : Config N (SequenceAverages.N0 G.T)} {U' : Config N (SequenceAverages.N0 G.T')}
    {q : Cube G.T G.hM G.hR} (hq : G.CubeOK U U' q) (B : Form1 N (SequenceAverages.N0 G.T)) (c : LBond G.T)
    (hc : initialFine G.T c ∈ G.X) (hj : c.1.1 ≤ (q.1 : ℕ) + 1)
    (hnear : ∀ i, |(initialFine G.T c i - ciSite q i).valMinAbs| ≤ 5 * ((G.S.L ^ (G.mw + (q.1 : ℕ)) : ℕ) : ℤ)) :
    SequenceAverages.Qseq G.T' (fun _ => True) (fun W => LogM (W : Mat)) U' (G.τ.transportF1 G.X B) (G.lbMap c hc) =
      SequenceAverages.Qseq G.T (fun _ => True) (fun W => LogM (W : Mat)) U B c := by
  have hqn := hq.2.2.1
  have hjn := G.lbond_scale_le c
  have hlat := G.lbond_inLat c
  have hlat' := G.lbond_inLat' c hc
  have hrad := G.radL_le_Pq hj
  have hPn : G.S.L ^ (G.mw + (q.1 : ℕ)) ≤ G.S.L ^ (G.mw + G.n) := Nat.pow_le_pow_right G.S.Lpos (by omega)
  have hL1 : (1 : ℤ) ≤ ((G.S.L ^ (G.mw + (q.1 : ℕ)) : ℕ) : ℤ) := by exact_mod_cast Nat.one_le_pow _ _ G.S.Lpos
  have hNz : (40 : ℤ) * ((G.S.L ^ (G.mw + (q.1 : ℕ)) : ℕ) : ℤ) < (SequenceAverages.N0 G.T : ℤ) := by
    have := G.hsm40
    have h : 40 * G.S.L ^ (G.mw + (q.1 : ℕ)) < SequenceAverages.N0 G.T := by
      show 40 * G.S.L ^ (G.mw + (q.1 : ℕ)) < SequenceAverages.N0 (walkSeq G.S G.n G.mw G.hmw G.hC); omega
    exact_mod_cast h
  have hNz' : (40 : ℤ) * ((G.S.L ^ (G.mw + (q.1 : ℕ)) : ℕ) : ℤ) < (SequenceAverages.N0 G.T' : ℤ) := by
    have := G.hsm40'
    have h : 40 * G.S.L ^ (G.mw + (q.1 : ℕ)) < SequenceAverages.N0 G.T' := by
      show 40 * G.S.L ^ (G.mw + (q.1 : ℕ)) < SequenceAverages.N0 (walkSeq G.S' G.n G.mw G.hmw' G.hC'); omega
    exact_mod_cast h
  have h7 := G.hρB9 _ hqn
  have hTz : (SequenceAverages.N0 G.T : ℤ) = (SequenceAverages.N0 (walkSeq G.S G.n G.mw G.hmw G.hC) : ℤ) := rfl
  have hTz' : (SequenceAverages.N0 G.T' : ℤ) = (SequenceAverages.N0 (walkSeq G.S' G.n G.mw G.hmw' G.hC') : ℤ) :=
    rfl
  have hradz : ((radL (SequenceAverages.hS G.T) c.1.1 0 : ℕ) : ℤ) ≤ 4 * ((G.S.L ^ (G.mw + (q.1 : ℕ)) : ℕ) : ℤ) := by
    exact_mod_cast hrad
  have hbox := G.box_gen hq hnear (r := ((radL (SequenceAverages.hS G.T) c.1.1 0 : ℕ) : ℤ)) (by omega)
  have hkT : c.1.1 ≤ G.T.k := by have := G.hjk; show c.1.1 ≤ G.S.k; omega
  have hkT' : c.1.1 ≤ G.T'.k := by have := G.hjk; show c.1.1 ≤ G.S'.k; rw [G.hk]; omega
  have e1 : upN (SequenceAverages.hS G.T) G.T.mT G.T.k c.1.1
      (SequenceAverages.crd G.T c.1.1 (G.T.ef (initialFine G.T c))) = initialFine G.T c :=
    upN_crd G.T c.1.1 hkT _ hlat
  have e2 : upN (SequenceAverages.hS G.T') G.T'.mT G.T'.k c.1.1
      (SequenceAverages.crd G.T' c.1.1 (G.T'.ef (G.τ.map (initialFine G.T c)))) = G.τ.map (initialFine G.T c) :=
    upN_crd G.T' c.1.1 hkT' _ hlat'
  rw [Qseq_bond, Qseq_bond, G.initialFine_lbMap]
  show Qcomp (SequenceAverages.hS G.T') G.T'.mT G.T'.k _ _ U' c.1.1 (G.τ.transportF1 G.X B) (G.τ.σ c.1.2.2)
      (SequenceAverages.crd G.T' c.1.1 (G.T'.ef (G.τ.map (initialFine G.T c)))) = _
  have key := Qcomp_agreeP₂ (σ := G.τ.σ) (SequenceAverages.hS G.T) (SequenceAverages.hS G.T') G.hS_eq U U' B (G.τ.transportF1 G.X B) (G.n + 1) G.lev_small G.lev_small' c.1.1 hkT hkT'
    (by omega) (SequenceAverages.crd G.T c.1.1 (G.T.ef (initialFine G.T c)))
    (SequenceAverages.crd G.T' c.1.1 (G.T'.ef (G.τ.map (initialFine G.T c)))) 0 (by
      rw [e1, e2]
      exact G.τ.agreeP_of_box hc hbox (by omega) (by omega)) (fun v hv μ => by
      rw [e1, e2]
      have hs : ∀ i, 2 * |v i| < (SequenceAverages.N0 G.T : ℤ) := fun i => by have := hv i; omega
      have hs' : ∀ i, 2 * |v i| < (SequenceAverages.N0 G.T' : ℤ) := fun i => by have := hv i; omega
      rw [← G.τ.map_ofs hc (hbox v hv).1 hs hs', GridMap.transportF1_apply]
      exact G.τ.transportL_map_mem (B μ) (hbox v hv).1 (hbox v hv).1) (by
      rw [e1]
      exact or_iff_not_imp_left.2 fun hσ v hv => G.box_good hq hnear
        (ρ := ((G.S.L ^ (G.mw + (q.1 : ℕ)) : ℕ) : ℤ)) (Int.natCast_nonneg _)
        (by have := G.radL_le_Pq1 hj; omega) hσ (fun l hl => G.radL_read_le (hl.trans_le hj)) hv
        (lbond_box_scale G.S G.hn G.mw G.hmw G.hC G.hMw (by have := G.hmw4; omega) c hv)) 0 (fun i => by simp) c.1.2.2
  have hz : (0 : Fin 4 → ℤ) ∘ G.τ.σ.symm = 0 := rfl
  rwa [hz, ofs_zero, ofs_zero] at key

end WGrid

namespace WGrid

variable (G : WGrid)

lemma lev_small'' (j : ℕ) (hj : j < G.n + 1) :
    2 * ((7 * SequenceAverages.hS G.T' + 2 : ℕ) : ℤ) < (nn (SequenceAverages.hS G.T') G.T'.mT G.T'.k j : ℤ) := by
  have := G.lev_small' j hj
  rwa [← G.hS_eq] at this

/-- The bonds of the layers of the second walk sequence have scales at most `n`. -/
lemma lbond_le' (c' : LBond G.T') : c'.1.1 ≤ G.n := by
  obtain ⟨-, -, hΩ, -, -⟩ := c'.property
  by_contra hgt
  push Not at hgt
  have e : G.T'.Ω c'.1.1 = ∅ := by
    show (walkSeq G.S' G.n G.mw G.hmw' G.hC').Ω _ = _
    rw [walkSeq_Ω, oldSeq_Ω_gt G.S' hgt]
    rfl
  rw [e] at hΩ
  rcases hΩ with h | h <;> exact absurd h (Set.notMem_empty _)

/-- **`Q` commutes with the transports** on the `1`-forms which vanish outside `□̃⁰` of a cube with `CubeOK`: the
transport of the forms on `X` and the transport of the data on the bonds of the layers. -/
theorem Qseq_transport [NeZero N] {U : Config N (SequenceAverages.N0 G.T)}
    {U' : Config N (SequenceAverages.N0 G.T')} {q : Cube G.T G.hM G.hR} (hq : G.CubeOK U U' q)
    (B : Form1 N (SequenceAverages.N0 G.T)) (hB : ∀ μ x, B μ x ≠ 0 → x ∈ enl q 0) :
    SequenceAverages.Qseq G.T' (fun _ => True) (fun W => LogM (W : Mat)) U' (G.τ.transportF1 G.X B) =
      G.transportD (SequenceAverages.Qseq G.T (fun _ => True) (fun W => LogM (W : Mat)) U B) := by
  have hqn := hq.2.2.1
  have hPn : G.S.L ^ (G.mw + (q.1 : ℕ)) ≤ G.S.L ^ (G.mw + G.n) := Nat.pow_le_pow_right G.S.Lpos (by omega)
  have hL1 : (1 : ℤ) ≤ ((G.S.L ^ (G.mw + (q.1 : ℕ)) : ℕ) : ℤ) := by exact_mod_cast Nat.one_le_pow _ _ G.S.Lpos
  have hNz : (40 : ℤ) * ((G.S.L ^ (G.mw + (q.1 : ℕ)) : ℕ) : ℤ) < (SequenceAverages.N0 G.T : ℤ) := by
    have := G.hsm40
    have h : 40 * G.S.L ^ (G.mw + (q.1 : ℕ)) < SequenceAverages.N0 G.T := by
      show 40 * G.S.L ^ (G.mw + (q.1 : ℕ)) < SequenceAverages.N0 (walkSeq G.S G.n G.mw G.hmw G.hC); omega
    exact_mod_cast h
  have hNz' : (40 : ℤ) * ((G.S.L ^ (G.mw + (q.1 : ℕ)) : ℕ) : ℤ) < (SequenceAverages.N0 G.T' : ℤ) := by
    have := G.hsm40'
    have h : 40 * G.S.L ^ (G.mw + (q.1 : ℕ)) < SequenceAverages.N0 G.T' := by
      show 40 * G.S.L ^ (G.mw + (q.1 : ℕ)) < SequenceAverages.N0 (walkSeq G.S' G.n G.mw G.hmw' G.hC'); omega
    exact_mod_cast h
  have h9 := G.hρB9 _ hqn
  have hkT : G.n ≤ G.T.k := by have := G.hjk; show G.n ≤ G.S.k; omega
  have hkT' : G.n ≤ G.T'.k := by have := G.hjk; show G.n ≤ G.S'.k; rw [G.hk]; omega
  -- the sites within `P`, their boxes of the radius `4P`
  have hX2 : ∀ z : Site (SequenceAverages.N0 G.T),
      (∀ i, |(z i - ciSite q i).valMinAbs| ≤ ((G.S.L ^ (G.mw + (q.1 : ℕ)) : ℕ) : ℤ)) →
      ∀ w : Fin 4 → ℤ, (∀ i, |w i| ≤ 4 * ((G.S.L ^ (G.mw + (q.1 : ℕ)) : ℕ) : ℤ)) → ofs z w ∈ G.X ∧
        G.τ.CorrAt U U' (ofs z w) := fun z hz => G.box_gen hq hz (by omega)
  funext c'
  by_cases hcase : ∃ c, ∃ hc : initialFine G.T c ∈ G.X, G.lbMap c hc = c' ∧ c.1.1 ≤ (q.1 : ℕ) + 1 ∧
      ∀ i, |(initialFine G.T c i - ciSite q i).valMinAbs| ≤ 5 * ((G.S.L ^ (G.mw + (q.1 : ℕ)) : ℕ) : ℤ)
  · obtain ⟨c, hc, rfl, hj, hn⟩ := hcase
    rw [G.transportD_map]
    exact G.Q_near hq B c hc hj hn
  -- the right side vanishes
  have hR : G.transportD (SequenceAverages.Qseq G.T (fun _ => True) (fun W => LogM (W : Mat)) U B) c' = 0 := by
    by_cases hex : ∃ c, ∃ hc : initialFine G.T c ∈ G.X, G.lbMap c hc = c'
    · obtain ⟨c, hc, rfl⟩ := hex
      rw [G.transportD_map, Qseq_bond]
      have hjn := G.lbond_scale_le c
      have hlat0 := initialFine_inLat G.T c
      have e1 := upN_crd G.T c.1.1 c.property.1 _ hlat0
      refine Qcomp_zero_of_box (SequenceAverages.hS G.T) U B (G.n + 1) G.lev_small c.1.1 c.property.1
        (by omega) _ (fun v hv μ => ?_) c.1.2.2
      rw [e1]
      by_contra hne
      have hzq := hB μ _ hne
      have hz := G.enl0_near hq hzq
      have hj := G.lbond_reach_scale_le hq c hzq hv rfl
      have hv' : ∀ i, |(-v) i| ≤ 4 * ((G.S.L ^ (G.mw + (q.1 : ℕ)) : ℕ) : ℤ) := fun i => by
        rw [Pi.neg_apply, abs_neg]
        have := hv i
        have : ((radL (SequenceAverages.hS G.T) c.1.1 0 : ℕ) : ℤ) ≤ 4 * ((G.S.L ^ (G.mw + (q.1 : ℕ)) : ℕ) : ℤ) := by
          exact_mod_cast G.radL_le_Pq hj
        omega
      have h2 := G.near_ofs q hz hv' (by omega)
      rw [ofs_ofs, add_neg_cancel, ofs_zero] at h2
      exact hcase ⟨c, hc, rfl, hj, fun i => (h2 i).trans (by omega)⟩
    · exact G.transportD_nmem _ hex
  rw [hR, Qseq_bond]
  -- the left side vanishes
  have hj := G.lbond_le' c'
  have hlat0 := initialFine_inLat G.T' c'
  have e1 := upN_crd G.T' c'.1.1 c'.property.1 _ hlat0
  refine Qcomp_zero_of_box (SequenceAverages.hS G.T') U' (G.τ.transportF1 G.X B) (G.n + 1) G.lev_small'' c'.1.1
    c'.property.1 (by omega) _ (fun v hv μ' => ?_) c'.1.2.2
  obtain ⟨μ, rfl⟩ := G.τ.σ.surjective μ'
  rw [e1, GridMap.transportF1_apply]
  by_contra hne
  have hex : ∃ z, z ∈ G.X ∩ G.X ∧ G.τ.map z = ofs (initialFine G.T' c') v := by
    by_contra hn
    exact hne (G.τ.transportL_nmem (B μ) hn)
  obtain ⟨z, ⟨hzX, -⟩, hzv⟩ := hex
  have hBz : B μ z ≠ 0 := by
    have := hne
    rw [← hzv] at this
    rwa [G.τ.transportL_map_mem (B μ) hzX hzX] at this
  have hzq := hB μ z hBz
  have hz := G.enl0_near hq hzq
  -- the scale of `c'` is at most `q + 1`, in the second setting
  have hτz : G.τ.map z ∈ enl (G.cm q) 0 :=
    (G.τ.mem_enl_map G.hk G.hL rfl q (by omega) hq.2.2.2.1 hq.2.2.2.2.1 0 hzX).1 hzq
  have hmw2 : 2 ≤ G.mw := by have h := G.heM; have h' : G.e + 1 ≤ G.mw := h; have := G.hme; omega
  have hj' : c'.1.1 ≤ (q.1 : ℕ) + 1 :=
    lbond_reach_scale_le_gen (N := N) G.S' G.hn' G.mw G.hmw' G.hC' G.hD' (G.cm q) hq.2.1 G.hMw' G.hR4' hmw2 c' hτz
      hv hzv
  have hvP : ∀ i, |v i| ≤ 4 * ((G.S.L ^ (G.mw + (q.1 : ℕ)) : ℕ) : ℤ) := fun i => by
    have := hv i
    have : ((radL (SequenceAverages.hS G.T') c'.1.1 0 : ℕ) : ℤ) ≤ 4 * ((G.S.L ^ (G.mw + (q.1 : ℕ)) : ℕ) : ℤ) := by
      rw [G.hS_eq]
      exact_mod_cast G.radL_le_Pq hj'
    omega
  have hv' : ∀ i, |(-(v ∘ G.τ.σ)) i| ≤ 4 * ((G.S.L ^ (G.mw + (q.1 : ℕ)) : ℕ) : ℤ) := fun i => by
    rw [Pi.neg_apply, abs_neg]; exact hvP _
  have hw2 := G.near_ofs q hz hv' (by omega)
  have hwX := (hX2 z hz _ hv').1
  have hs : ∀ i, 2 * |(-(v ∘ G.τ.σ)) i| < (SequenceAverages.N0 G.T : ℤ) := fun i => by have := hv' i; omega
  have hs' : ∀ i, 2 * |(-(v ∘ G.τ.σ)) i| < (SequenceAverages.N0 G.T' : ℤ) := fun i => by have := hv' i; omega
  have hτw : initialFine G.T' c' = G.τ.map (ofs z (-(v ∘ G.τ.σ))) := by
    have e2 : (-(v ∘ G.τ.σ)) ∘ G.τ.σ.symm = -v := by
      funext i; exact congrArg (fun j => -v j) (G.τ.σ.apply_symm_apply i)
    rw [G.τ.map_ofs hzX hwX hs hs', e2, hzv, ofs_ofs, add_neg_cancel, ofs_zero]
  refine hcase ⟨G.mkBond c' hwX hτw, by rw [G.initialFine_mkBond]; exact hwX, G.lbMap_mkBond c' hwX hτw, hj', ?_⟩
  rw [G.initialFine_mkBond]
  exact fun i => (hw2 i).trans (by omega)

end WGrid

namespace WGrid

variable (G : WGrid)

/-- **`eq:walk-locality` for `Qh²_□`** (`lem:local-units`(ii)): `1`-forms to data on the bonds of the layers. -/
theorem famTransport_luQ [NeZero N] (𝔔 : DomFamily (S := G.T) (hM := G.hM) (hR := G.hR) (N := N)) (RW : ℕ) :
    FamTransport G.τ G.hk (G.τ.transportF1 (N := N) G.X) G.transportD 𝔔
      (fun ω => ω.X) (fun ω => ω.X) (G.ω1 RW)
      (fun q Φ => LinearMap.toContinuousLinearMap
        (SequenceAverages.Qseq G.T (fun _ => True) (fun W => LogM (W : Mat)) Φ.U ∘ₗ
          HL (fun x => hWDir _ G.hM G.hR G.hD q.1 x ^ 2)))
      (G.ω1' RW)
      (fun q Φ => LinearMap.toContinuousLinearMap
        (SequenceAverages.Qseq G.T' (fun _ => True) (fun W => LogM (W : Mat)) Φ.U ∘ₗ
          HL (fun x => hWDir _ G.hM' G.hR' G.hD' q.1 x ^ 2))) :=
  G.famTransport_one _ _ 𝔔 RW _ _ fun q q' hq' Φ Φ' hok A => by
    obtain ⟨c', hc'⟩ := q'
    simp only at hq'
    subst hq'
    simp only [LinearMap.coe_toContinuousLinearMap', LinearMap.comp_apply]
    have hH : HL (fun x => hWDir _ G.hM' G.hR' G.hD' (G.cm q.1) x ^ 2) (G.τ.transportF1 G.X A) =
        G.τ.transportF1 G.X (HL (fun x => hWDir _ G.hM G.hR G.hD q.1 x ^ 2) A) := by
      funext ν'
      obtain ⟨ν, rfl⟩ := G.τ.σ.surjective ν'
      rw [GridMap.transportF1_apply]
      refine Eq.trans ?_ (G.h2_transport hok (A ν))
      exact congrArg (hmulL fun x => hWDir _ G.hM' G.hR' G.hD' (G.cm q.1) x ^ 2) (GridMap.transportF1_apply G.τ G.X A ν)
    rw [hH]
    exact G.Qseq_transport hok _ fun μ x hx => G.h2_supp q.1 (A μ) x hx

end WGrid

end GridMaps
end CoreLean
