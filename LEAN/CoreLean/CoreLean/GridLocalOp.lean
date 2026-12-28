module

public import CoreLean.GridQStar
public import CoreLean.GridHess

@[expose] public section

/-! # Local operators on `1`-forms under grid maps

`local_transportF1`: operators `O`, `O'` on the `1`-forms of the two tori which read a box of the radius `r` (`O A` vanishes
at `x` when `A` vanishes on the box around `x`) and agree at matching sites near a cube with `CubeOK` commute with the
transport on `X` on the forms supported near the cube. Applied to the Hessian (`hessOp_transport`). -/

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace GridMaps

open Lattices WalkLocal WalkFamilies WalkBridge PartitionUnity RetainedUnit LatticePaths SmallFieldDecay
  CompressedInverse SmallFieldBlocks Blocks

variable {N : ℕ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

namespace WGrid

variable (G : WGrid)

/-- **Local operators on `1`-forms commute with the transport on `X`** on the forms supported within `s` of the centre
of a cube with `CubeOK`. -/
theorem local_transportF1 {U : Config N (SequenceAverages.N0 G.T)} {U' : Config N (SequenceAverages.N0 G.T')}
    {q : Cube G.T G.hM G.hR} (hq : G.CubeOK U U' q)
    (O : Form1 N (SequenceAverages.N0 G.T) → Form1 N (SequenceAverages.N0 G.T))
    (O' : Form1 N (SequenceAverages.N0 G.T') → Form1 N (SequenceAverages.N0 G.T')) (r : ℕ) (s : ℤ)
    (hs : s + 2 * (r : ℤ) ≤ (G.ρB q.1 : ℤ)) (hs0 : 0 ≤ s)
    (hsN : 2 * (s + 2 * (r : ℤ)) < (SequenceAverages.N0 G.T : ℤ))
    (hsN' : 2 * (s + 2 * (r : ℤ)) < (SequenceAverages.N0 G.T' : ℤ))
    (hO : ∀ A x, (∀ v : Fin 4 → ℤ, (∀ i, |v i| ≤ (r : ℤ)) → ∀ ρ, A ρ (ofs x v) = 0) → ∀ κ, O A κ x = 0)
    (hO' : ∀ A x, (∀ v : Fin 4 → ℤ, (∀ i, |v i| ≤ (r : ℤ)) → ∀ ρ, A ρ (ofs x v) = 0) → ∀ κ, O' A κ x = 0)
    (hagree : ∀ A A' x, (∀ i, |(x i - ciSite q i).valMinAbs| ≤ s + r) → FAgreeP G.τ.σ A A' x (G.τ.map x) r →
      ∀ κ, O' A' (G.τ.σ κ) (G.τ.map x) = O A κ x)
    (A : Form1 N (SequenceAverages.N0 G.T))
    (hA : ∀ ρ y, A ρ y ≠ 0 → ∀ i, |(y i - ciSite q i).valMinAbs| ≤ s) :
    O' (G.τ.transportF1 G.X A) = G.τ.transportF1 G.X (O A) := by
  have hr0 : (0 : ℤ) ≤ (r : ℤ) := by positivity
  have hbox : ∀ z : Site (SequenceAverages.N0 G.T), (∀ i, |(z i - ciSite q i).valMinAbs| ≤ s + r) →
      ∀ w : Fin 4 → ℤ, (∀ i, |w i| ≤ (r : ℤ)) → ofs z w ∈ G.X ∧
        G.τ.CorrAt U U' (ofs z w) := fun z hz => G.box_gen hq hz (by omega)
  have hX : ∀ z : Site (SequenceAverages.N0 G.T), (∀ i, |(z i - ciSite q i).valMinAbs| ≤ s + r) → z ∈ G.X :=
    fun z hz => by have := (hbox z hz 0 (fun i => by simp)).1; rwa [ofs_zero] at this
  funext κ' y'
  obtain ⟨κ, rfl⟩ := G.τ.σ.surjective κ'
  rw [GridMap.transportF1_apply]
  by_cases hy : ∃ x : Site (SequenceAverages.N0 G.T), (∀ i, |(x i - ciSite q i).valMinAbs| ≤ s + r) ∧ G.τ.map x = y'
  · obtain ⟨x, hx, rfl⟩ := hy
    have hxX := hX x hx
    rw [G.τ.transportL_map_mem _ hxX hxX]
    refine hagree A _ x hx (fun v hv ρ => ?_) κ
    have hs1 : ∀ i, 2 * |v i| < (SequenceAverages.N0 G.T : ℤ) := fun i => by have := hv i; omega
    have hs2 : ∀ i, 2 * |v i| < (SequenceAverages.N0 G.T' : ℤ) := fun i => by have := hv i; omega
    have hw := (hbox x hx v hv).1
    rw [GridMap.transportF1_apply]
    rw [← G.τ.map_ofs hxX hw hs1 hs2]
    exact G.τ.transportL_map_mem _ hw hw
  · -- the left side vanishes
    have hL : O' (G.τ.transportF1 G.X A) (G.τ.σ κ) y' = 0 := by
      refine hO' _ y' (fun v hv ρ' => ?_) (G.τ.σ κ)
      obtain ⟨ρ, rfl⟩ := G.τ.σ.surjective ρ'
      rw [GridMap.transportF1_apply]
      by_contra hne
      have hex : ∃ z, z ∈ G.X ∩ G.X ∧ G.τ.map z = ofs y' v := by
        by_contra hn
        exact hne (G.τ.transportL_nmem (A ρ) hn)
      obtain ⟨z, ⟨hzX, -⟩, hzv⟩ := hex
      have hAz : A ρ z ≠ 0 := by
        have := hne
        rw [← hzv] at this
        rwa [G.τ.transportL_map_mem (A ρ) hzX hzX] at this
      have hz := hA ρ z hAz
      have hv' : ∀ i, |(-(v ∘ G.τ.σ)) i| ≤ (r : ℤ) := fun i => by rw [Pi.neg_apply, abs_neg]; exact hv _
      have e2 : (-(v ∘ G.τ.σ)) ∘ G.τ.σ.symm = -v := by
        funext i; exact congrArg (fun j => -v j) (G.τ.σ.apply_symm_apply i)
      have hzr : ∀ i, |(z i - ciSite q i).valMinAbs| ≤ s + r := fun i => by have := hz i; omega
      have hw := (hbox z hzr _ hv').1
      have hs1 : ∀ i, 2 * |(-(v ∘ G.τ.σ)) i| < (SequenceAverages.N0 G.T : ℤ) := fun i => by have := hv' i; omega
      have hs2 : ∀ i, 2 * |(-(v ∘ G.τ.σ)) i| < (SequenceAverages.N0 G.T' : ℤ) := fun i => by have := hv' i; omega
      refine hy ⟨ofs z (-(v ∘ G.τ.σ)), G.near_ofs q hz hv' (by omega), ?_⟩
      rw [G.τ.map_ofs hzX hw hs1 hs2, e2, hzv, ofs_ofs, add_neg_cancel, ofs_zero]
    rw [hL]
    by_cases hy' : ∃ x, x ∈ G.X ∩ G.X ∧ G.τ.map x = y'
    · obtain ⟨x, ⟨hxX, -⟩, rfl⟩ := hy'
      rw [G.τ.transportL_map_mem _ hxX hxX]
      refine (hO A x (fun v hv ρ => ?_) κ).symm
      by_contra hne
      have hz := hA ρ _ hne
      have hv' : ∀ i, |(-v) i| ≤ (r : ℤ) := fun i => by rw [Pi.neg_apply, abs_neg]; exact hv i
      have h2 := G.near_ofs q hz hv' (by omega)
      rw [ofs_ofs, add_neg_cancel, ofs_zero] at h2
      exact hy ⟨x, h2, rfl⟩
    · rw [G.τ.transportL_nmem _ hy']

end WGrid

namespace WGrid

variable (G : WGrid)

/-- **The Hessian commutes with the transport on `X`** on the `1`-forms supported within `s` of the centre of a cube
with `CubeOK`, `s + 6 ≤ ρ_B`. -/
theorem hessOp_transport [NeZero N] {Gg : GaugeGroup N} (hG : Gg.LieInput) (a : ℂ) (ha : a ≠ 0)
    {U : Config N (SequenceAverages.N0 G.T)} {U' : Config N (SequenceAverages.N0 G.T')}
    {q : Cube G.T G.hM G.hR} (hq : G.CubeOK U U' q) (s : ℤ) (hs0 : 0 ≤ s) (hs : s + 6 ≤ (G.ρB q.1 : ℤ))
    (hsN : 2 * (s + 6) < (SequenceAverages.N0 G.T : ℤ)) (hsN' : 2 * (s + 6) < (SequenceAverages.N0 G.T' : ℤ))
    (A : Form1 N (SequenceAverages.N0 G.T)) (hA : ∀ ρ y, A ρ y ≠ 0 → ∀ i, |(y i - ciSite q i).valMinAbs| ≤ s) :
    hessOp a hG U' (G.τ.transportF1 G.X A) = G.τ.transportF1 G.X (hessOp a hG U A) := by
  have h8 : 2 * 4 < (SequenceAverages.N0 G.T : ℤ) := by omega
  have h8' : 2 * 4 < (SequenceAverages.N0 G.T' : ℤ) := by omega
  refine G.local_transportF1 hq (hessOp a hG U) (hessOp a hG U') 2 s (by omega) hs0 (by omega) (by omega)
    (fun B x hB κ => ?_) (fun B x hB κ => ?_) (fun B B' x hx hBB κ => ?_) A hA
  · rw [hessOp_agree a hG (U := U) (U' := U) (x' := x) (fun _ _ _ => rfl) (A := 0) (A' := B) (fun v hv ρ => hB v hv ρ) κ h8 h8]
    exact congrFun (congrFun ((hessLin a hG ha U).map_zero) κ) x
  · rw [hessOp_agree a hG (U := U') (U' := U') (x' := x) (fun _ _ _ => rfl) (A := 0) (A' := B) (fun v hv ρ => hB v hv ρ) κ h8' h8']
    exact congrFun (congrFun ((hessLin a hG ha U').map_zero) κ) x
  · have hbox := G.box_gen hq hx (r := 4) (by omega)
    have hxX : x ∈ G.X := by have := (hbox 0 (fun i => by simp)).1; rwa [ofs_zero] at this
    have hTz : (SequenceAverages.N0 G.T : ℤ) = (SequenceAverages.N0 (walkSeq G.S G.n G.mw G.hmw G.hC) : ℤ) := rfl
    have hTz' : (SequenceAverages.N0 G.T' : ℤ) = (SequenceAverages.N0 (walkSeq G.S' G.n G.mw G.hmw' G.hC') : ℤ) :=
      rfl
    exact hessOp_agreeP a hG (G.τ.agreeP_of_box hxX hbox (by omega) (by omega)) hBB κ h8 h8'

end WGrid

section DDs

variable {n n' : ℕ} [NeZero n] [NeZero n'] (a : ℂ)

/-- **`D^*_𝐔A` at matching sites.** -/
lemma Ds1_agree {U : Config N n} {U' : Config N n'} {y : Site n} {y' : Site n'} (h : AgreeOn U U' y y' 2)
    {A : Form1 N n} {A' : Form1 N n'} (hA : FAgree A A' y y' 1) : Ds1 a U' A' y' = Ds1 a U A y := by
  unfold Ds1 Dbw
  refine Finset.sum_congr rfl fun μ _ => ?_
  have hv : U'.val ⟨y', μ, false⟩ = U.val ⟨y, μ, false⟩ := by
    have := val_agree h 0 (fun i => by simp) μ false
    rwa [ofs_zero, ofs_zero] at this
  rw [hv, sub_unit_eq_ofs, sub_unit_eq_ofs, hA.zero μ,
    hA _ (fun i => abs_single_le_one μ i (c := -1) (by simp)) μ]

/-- **`D_𝐔D^*_𝐔A` at matching bonds.** -/
lemma D0Ds1_agree {U : Config N n} {U' : Config N n'} {y : Site n} {y' : Site n'} (h : AgreeOn U U' y y' 3)
    {A : Form1 N n} {A' : Form1 N n'} (hA : FAgree A A' y y' 2) (κ : Fin 4) :
    D0 a U' (Ds1 a U' A') κ y' = D0 a U (Ds1 a U A) κ y := by
  unfold D0 Dfw
  have hs : ∀ i, |(Pi.single κ (1 : ℤ) : Fin 4 → ℤ) i| + 2 ≤ 3 := fun i => by
    have := abs_single_le_one κ i (c := 1) (by simp); omega
  have hs1 : ∀ i, |(Pi.single κ (1 : ℤ) : Fin 4 → ℤ) i| + 1 ≤ 2 := fun i => by
    have := abs_single_le_one κ i (c := 1) (by simp); omega
  rw [h.zero κ, Ds1_agree a (h.mono (by norm_num)) (hA.mono (by norm_num)), add_unit_eq_ofs, add_unit_eq_ofs,
    Ds1_agree a (h.shift _ 2 hs) (hA.shift _ 1 hs1)]

end DDs

namespace WGrid

variable (G : WGrid)

/-- **`D_𝐔D^*_𝐔` commutes with the transport on `X`** on the `1`-forms supported within `s` of a cube with `CubeOK`. -/
theorem D0Ds1_transport [NeZero N] (a : ℂ) {U : Config N (SequenceAverages.N0 G.T)}
    {U' : Config N (SequenceAverages.N0 G.T')} {q : Cube G.T G.hM G.hR} (hq : G.CubeOK U U' q) (s : ℤ) (hs0 : 0 ≤ s)
    (hs : s + 5 ≤ (G.ρB q.1 : ℤ)) (hsN : 2 * (s + 5) < (SequenceAverages.N0 G.T : ℤ))
    (hsN' : 2 * (s + 5) < (SequenceAverages.N0 G.T' : ℤ)) (A : Form1 N (SequenceAverages.N0 G.T))
    (hA : ∀ ρ y, A ρ y ≠ 0 → ∀ i, |(y i - ciSite q i).valMinAbs| ≤ s) :
    D0 a U' (Ds1 a U' (G.τ.transportF1 G.X A)) = G.τ.transportF1 G.X (D0 a U (Ds1 a U A)) := by
  refine G.local_transportF1 hq (fun B => D0 a U (Ds1 a U B)) (fun B => D0 a U' (Ds1 a U' B)) 2 s (by omega) hs0
    (by omega) (by omega) (fun B x hB κ => ?_) (fun B x hB κ => ?_) (fun B B' x hx hBB κ => ?_) A hA
  · have := D0Ds1_agree a (U := U) (U' := U) (y' := x) (fun _ _ _ => rfl) (A := 0) (A' := B)
      (fun v hv ρ => hB v hv ρ) κ
    rw [this]
    simp [D0, Ds1, Dfw, Dbw, Ad]
  · have := D0Ds1_agree a (U := U') (U' := U') (y' := x) (fun _ _ _ => rfl) (A := 0) (A' := B)
      (fun v hv ρ => hB v hv ρ) κ
    rw [this]
    simp [D0, Ds1, Dfw, Dbw, Ad]
  · have hbox := G.box_gen hq hx (r := 3) (by omega)
    have hxX : x ∈ G.X := by have := (hbox 0 (fun i => by simp)).1; rwa [ofs_zero] at this
    have hTz : (SequenceAverages.N0 G.T : ℤ) = (SequenceAverages.N0 (walkSeq G.S G.n G.mw G.hmw G.hC) : ℤ) := rfl
    have hTz' : (SequenceAverages.N0 G.T' : ℤ) = (SequenceAverages.N0 (walkSeq G.S' G.n G.mw G.hmw' G.hC') : ℤ) :=
      rfl
    exact D0Ds1_agreeP a (G.τ.agreeP_of_box hxX hbox (by omega) (by omega)) hBB κ

end WGrid

namespace WGrid

open SequenceIndex BlockFormDirichlet.LayerBump MultiscaleAverages

variable (G : WGrid)

/-- The bonds of the layers of the walk sequence have scales at most `n`. -/
lemma lbond_le (c : LBond G.T) : c.1.1 ≤ G.n := by
  obtain ⟨-, -, hΩ, -, -⟩ := c.property
  by_contra hgt
  push Not at hgt
  have e : G.T.Ω c.1.1 = ∅ := by
    show (walkSeq G.S G.n G.mw G.hmw G.hC).Ω _ = _
    rw [walkSeq_Ω, oldSeq_Ω_gt G.S hgt]
    rfl
  rw [e] at hΩ
  rcases hΩ with h | h <;> exact absurd h (Set.notMem_empty _)

/-- **`Q` of a form supported in `□̃⁰` vanishes off the bonds near the cube** (`NearB`). -/
lemma Qseq_supp [NeZero N] {U : Config N (SequenceAverages.N0 G.T)} {U' : Config N (SequenceAverages.N0 G.T')}
    {q : Cube G.T G.hM G.hR} (hq : G.CubeOK U U' q) (B : Form1 N (SequenceAverages.N0 G.T))
    (hB : ∀ μ x, B μ x ≠ 0 → x ∈ enl q 0) (c : LBond G.T)
    (hc : SequenceAverages.Qseq G.T (fun _ => True) (fun W => LogM (W : Mat)) U B c ≠ 0) : G.NearB q c := by
  have hqn := hq.2.2.1
  have hPn : G.S.L ^ (G.mw + (q.1 : ℕ)) ≤ G.S.L ^ (G.mw + G.n) := Nat.pow_le_pow_right G.S.Lpos (by omega)
  have hL1 : (1 : ℤ) ≤ ((G.S.L ^ (G.mw + (q.1 : ℕ)) : ℕ) : ℤ) := by exact_mod_cast Nat.one_le_pow _ _ G.S.Lpos
  have hNz : (40 : ℤ) * ((G.S.L ^ (G.mw + (q.1 : ℕ)) : ℕ) : ℤ) < (SequenceAverages.N0 G.T : ℤ) := by
    have := G.hsm40
    have h : 40 * G.S.L ^ (G.mw + (q.1 : ℕ)) < SequenceAverages.N0 G.T := by
      show 40 * G.S.L ^ (G.mw + (q.1 : ℕ)) < SequenceAverages.N0 (walkSeq G.S G.n G.mw G.hmw G.hC); omega
    exact_mod_cast h
  by_contra hfar
  apply hc
  rw [Qseq_bond]
  have hlat0 := initialFine_inLat G.T c
  have e1 := upN_crd G.T c.1.1 c.property.1 _ hlat0
  refine Qcomp_zero_of_box (SequenceAverages.hS G.T) U B (G.n + 1) G.lev_small c.1.1 c.property.1
    (by have := G.lbond_le c; omega) _ (fun v hv μ => ?_) c.1.2.2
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
  exact hfar ⟨hj, fun i => (h2 i).trans (by omega)⟩

/-- **A multiplication of the data by weights which agree at the bonds and their images.** -/
lemma mulW_transport (w : LBond G.T → ℂ) (w' : LBond G.T' → ℂ)
    (hw : ∀ c (hc : initialFine G.T c ∈ G.X), w' (G.lbMap c hc) = w c) (ν : LBond G.T → Mat) :
    ConcretePairing.mulW w' (G.transportD ν) = G.transportD (ConcretePairing.mulW w ν) := by
  funext c'
  show w' c' • G.transportD ν c' = _
  by_cases hex : ∃ c, ∃ hc : initialFine G.T c ∈ G.X, G.lbMap c hc = c'
  · obtain ⟨c, hc, rfl⟩ := hex
    rw [G.transportD_map, G.transportD_map, hw c hc]
    rfl
  · rw [G.transportD_nmem _ hex, G.transportD_nmem _ hex, smul_zero]

/-- **The constraint operator `Q^*𝖺Q` of the walk sequence commutes with the transport on `X`** on the `1`-forms
supported in `□̃⁰` of a cube with `CubeOK`. -/
theorem constraintOp_transport [NeZero N] {U : Config N (SequenceAverages.N0 G.T)}
    {U' : Config N (SequenceAverages.N0 G.T')} {q : Cube G.T G.hM G.hR} (hq : G.CubeOK U U' q) (aa : ℂ)
    (B : Form1 N (SequenceAverages.N0 G.T)) (hB : ∀ μ x, B μ x ≠ 0 → x ∈ enl q 0) :
    SequenceAverages.constraintOp G.T' (fun _ => True) (fun W => LogM (W : Mat)) U' aa (G.τ.transportF1 G.X B) =
      G.τ.transportF1 G.X (SequenceAverages.constraintOp G.T (fun _ => True) (fun W => LogM (W : Mat)) U aa B) := by
  unfold SequenceAverages.constraintOp
  simp only [LinearMap.comp_apply]
  rw [G.Qseq_transport hq B hB, G.mulW_transport _ _ (fun c hc => by rw [G.ac_lbMap])]
  refine G.QseqStar_transport hq _ fun c hc => G.Qseq_supp hq B hB c fun h0 => hc ?_
  change (_ : ℂ) • SequenceAverages.Qseq G.T (fun _ => True) (fun W => LogM (W : Mat)) U B c = (0 : Mat)
  rw [h0, smul_zero]

end WGrid

namespace WGrid

variable (G : WGrid)

lemma transportF1_add (A B : Form1 N (SequenceAverages.N0 G.T)) :
    G.τ.transportF1 G.X (A + B) = G.τ.transportF1 G.X A + G.τ.transportF1 G.X B := by
  funext μ
  exact map_add (G.τ.transportL G.X) (A _) (B _)

/-- **`Δ(𝐔) + DD^* + Q^*Q` of the walk sequence commutes with the transport on `X`** on the `1`-forms supported in
`□̃⁰` of a cube with `CubeOK`. -/
theorem Asop_transport [NeZero N] {Gg : GaugeGroup N} (hG : Gg.LieInput) {U : Config N (SequenceAverages.N0 G.T)}
    {U' : Config N (SequenceAverages.N0 G.T')} {q : Cube G.T G.hM G.hR} (hq : G.CubeOK U U' q)
    (B : Form1 N (SequenceAverages.N0 G.T)) (hB : ∀ μ x, B μ x ≠ 0 → x ∈ enl q 0) :
    Asop G.T' hG U' (G.τ.transportF1 G.X B) = G.τ.transportF1 G.X (Asop G.T hG U B) := by
  have hqn := hq.2.2.1
  have hPn : G.S.L ^ (G.mw + (q.1 : ℕ)) ≤ G.S.L ^ (G.mw + G.n) := Nat.pow_le_pow_right G.S.Lpos (by omega)
  have hL12 : 12 ≤ G.S.L ^ (G.mw + (q.1 : ℕ)) :=
    (show 12 ≤ G.S.L ^ G.mw from G.hM).trans (Nat.pow_le_pow_right G.S.Lpos (by omega))
  have hP : (12 : ℤ) ≤ ((G.S.L ^ (G.mw + (q.1 : ℕ)) : ℕ) : ℤ) := by exact_mod_cast hL12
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
  have h3 := G.hρB3 _ hqn
  have hBn : ∀ ρ y, B ρ y ≠ 0 → ∀ i, |(y i - ciSite q i).valMinAbs| ≤ ((G.S.L ^ (G.mw + (q.1 : ℕ)) : ℕ) : ℤ) :=
    fun ρ y hy => G.enl0_near hq (hB ρ y hy)
  have ha : ((SequenceAverages.a0 G.T : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (SequenceAverages.a0_pos G.T).ne'
  show hessOp ((SequenceAverages.a0 G.T' : ℝ) : ℂ) hG U' (G.τ.transportF1 G.X B) +
      D0 ((SequenceAverages.a0 G.T' : ℝ) : ℂ) U' (Ds1 ((SequenceAverages.a0 G.T' : ℝ) : ℂ) U'
        (G.τ.transportF1 G.X B)) +
      SequenceAverages.constraintOp G.T' (fun _ => True) (fun W => LogM (W : Mat)) U' ((1 : ℝ) : ℂ)
        (G.τ.transportF1 G.X B) =
    G.τ.transportF1 G.X (hessOp ((SequenceAverages.a0 G.T : ℝ) : ℂ) hG U B +
      D0 ((SequenceAverages.a0 G.T : ℝ) : ℂ) U (Ds1 ((SequenceAverages.a0 G.T : ℝ) : ℂ) U B) +
      SequenceAverages.constraintOp G.T (fun _ => True) (fun W => LogM (W : Mat)) U ((1 : ℝ) : ℂ) B)
  rw [G.a0_eq, G.transportF1_add, G.transportF1_add,
    G.hessOp_transport hG _ ha hq _ (by omega) (by omega) (by omega) (by omega) B hBn,
    G.D0Ds1_transport _ hq _ (by omega) (by omega) (by omega) (by omega) B hBn,
    G.constraintOp_transport hq _ B hB]

end WGrid

end GridMaps
end CoreLean
