module

public import CoreLean.WalkProjI
public import CoreLean.GridScalarFam

@[expose] public section

/-! # The averages `Q'` and `Q'^*` under grid maps

`Q'^*` at a site reads the transport from its block centre and the argument at the centre
(`Qsd_apply`: `(Q'^*Rf)(x) = Ad(W(bc x, x))⁻¹f(bc x)`), and `Q'` at a point of `𝐁` the average over its block
(`Qd_apply`). At the sites whose box of the radius `R` lies in `X`, with the configurations related, the block centre,
the transports from it, and hence both operators are carried by `τ` (`GridMap.block_agree`, `GridMap.Qsd_pt`,
`GridMap.Qd_pt`). -/

noncomputable section

namespace CoreLean
namespace GridMaps

open Lattices WalkLocal WalkFamilies LatticePaths SmallFieldDecay SmallFieldBlocks Blocks

variable {N : ℕ}

/-- **The average over a block at matching sites** reads the scale, the transports from the site, and the argument on
the block; the offset `v` of the block goes to the permuted offset. -/
lemma avgW_agreeP (σ : Equiv.Perm (Fin 4)) {n n' : ℕ} [NeZero n] [NeZero n'] (D : DomSeq n) (D' : DomSeq n')
    (W : Site n → Site n → (Matrix (Fin N) (Fin N) ℂ)ˣ) (W' : Site n' → Site n' → (Matrix (Fin N) (Fin N) ℂ)ˣ)
    (f : Site n → Matrix (Fin N) (Fin N) ℂ) (f' : Site n' → Matrix (Fin N) (Fin N) ℂ) (y : Site n) (y' : Site n')
    (hL : D'.L = D.L) (hsc : D'.sc y' = D.sc y)
    (hw : ∀ v : Fin 4 → ℤ, (∀ i, |v i| ≤ (half D.L (D.sc y) : ℤ)) → W' y' (ofs y' (v ∘ σ.symm)) = W y (ofs y v))
    (hf : ∀ v : Fin 4 → ℤ, (∀ i, |v i| ≤ (half D.L (D.sc y) : ℤ)) → f' (ofs y' (v ∘ σ.symm)) = f (ofs y v)) :
    avgW D' W' y' f' = avgW D W y f := by
  unfold avgW phi
  rw [hL, hsc]
  congr 1
  rw [← sum_box_perm σ]
  refine Finset.sum_congr rfl fun o ho => ?_
  have hb : ∀ i, |((fun ν => ((o ν : ℤ) - half D.L (D.sc y) : ℤ)) : Fin 4 → ℤ) i| ≤ (half D.L (D.sc y) : ℤ) := by
    intro i
    have hh : 2 * half D.L (D.sc y) + 1 = D.L ^ D.sc y := two_half_add_one D.L_odd _
    have := Finset.mem_range.1 (Fintype.mem_piFinset.1 ho i)
    rw [abs_le]
    constructor <;> push_cast <;> omega
  exact congrArg₂ (fun A B => Ad A B) (hw _ hb) (hf _ hb)

/-- The average of a function which vanishes on the block vanishes. -/
lemma avgW_zero {n : ℕ} [NeZero n] (D : DomSeq n) (W : Site n → Site n → (Matrix (Fin N) (Fin N) ℂ)ˣ)
    (f : Site n → Matrix (Fin N) (Fin N) ℂ) (y : Site n)
    (hf : ∀ v : Fin 4 → ℤ, (∀ i, |v i| ≤ (half D.L (D.sc y) : ℤ)) → f (ofs y v) = 0) : avgW D W y f = 0 := by
  rw [avgW_agreeP 1 D D W W 0 f y y rfl rfl (fun v _ => rfl) (fun v hv => hf v hv)]
  unfold avgW
  simp [Ad]

/-- **`Q'^*R` at a site**: `Ad(W(bc x, x))⁻¹f(bc x)`. -/
lemma Qsd_apply [NeZero N] (T : SeqDom) (U : Config N (SequenceAverages.N0 T))
    (f : Site (SequenceAverages.N0 T) → Matrix (Fin N) (Fin N) ℂ) (x : Site (SequenceAverages.N0 T)) :
    Qsd T U f x = Ad (SFBounds.Wf T U (bc T.toDomSeq x) x)⁻¹ (f (bc T.toDomSeq x)) := by
  classical
  show SequenceOperators.QpseqStar T (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) U
    (SFBounds.RpL T f) x = _
  rw [SFBounds.QpseqStar_eq]
  show Ad _ (SFBounds.extB T (SFBounds.RpL T f) (bc T.toDomSeq x)) = _
  unfold SFBounds.extB
  rw [dite_eq_left_of_eq_true (eq_true (SFBounds.bc_mem_detB T x))]
  show Ad _ (f (SFBounds.ptOfBP T (SFBounds.toBP T _ _))) = _
  rw [SFBounds.ptOfBP_toBP]

/-- **`Q'` at a site**: the average over the block at the points of `𝐁`, `0` elsewhere. -/
lemma Qd_apply [NeZero N] (T : SeqDom) (U : Config N (SequenceAverages.N0 T))
    (f : Site (SequenceAverages.N0 T) → Matrix (Fin N) (Fin N) ℂ) (y : Site (SequenceAverages.N0 T)) :
    Qd T U f y = if y ∈ detB T.toDomSeq then avgW T.toDomSeq (SFBounds.Wf T U) y f else 0 := by
  classical
  show SFBounds.extB T (SequenceOperators.Qpseq T (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) U f)
    y = _
  unfold SFBounds.extB
  split_ifs with hy
  · rw [SFBounds.Qpseq_eq, SFBounds.ptOfBP_toBP]
  · rfl

section Blocks

variable {T T' : SeqDom} {n : ℕ} {X : Set (Site (SequenceAverages.N0 T))}

/-- **The block of a site under a grid map**: at a site whose box of the radius `R` lies in `X` with the configurations
related, `τ` carries the block centre, the transports from it to the site and to the points of the block, and the
offsets in the block. -/
theorem GridMap.block_agree (τ : GridMap T T' n X) (hk : T'.k = T.k) (hL : T'.L = T.L)
    (U : Config N (SequenceAverages.N0 T)) (U' : Config N (SequenceAverages.N0 T'))
    {x : Site (SequenceAverages.N0 T)} (hx : x ∈ X)
    (hsc : T'.toDomSeq.sc (τ.map x) = T.toDomSeq.sc x)
    (hscn : T.toDomSeq.sc x ≤ T.mM + n + 1) (R : ℕ)
    (hbox : ∀ w : Fin 4 → ℤ, (∀ i, |w i| ≤ (R : ℤ)) → ofs x w ∈ X ∧ τ.CorrAt U U' (ofs x w))
    (hR : 2 * (half T.L (T.toDomSeq.sc x) : ℤ) +
      (radW (SequenceAverages.hS T) (T.toDomSeq.sc x) : ℤ) + 1 ≤ (R : ℤ))
    (hRN : 4 * (R : ℤ) < (SequenceAverages.N0 T : ℤ)) (hRN' : 4 * (R : ℤ) < (SequenceAverages.N0 T' : ℤ)) :
    bc T.toDomSeq x ∈ X ∧ bc T'.toDomSeq (τ.map x) = τ.map (bc T.toDomSeq x) ∧
      SFBounds.Wf T' U' (bc T'.toDomSeq (τ.map x)) (τ.map x) = SFBounds.Wf T U (bc T.toDomSeq x) x ∧
      ∀ w : Fin 4 → ℤ, (∀ i, |w i| ≤ (half T.L (T.toDomSeq.sc x) : ℤ)) →
        ofs (bc T.toDomSeq x) w ∈ X ∧
        τ.map (ofs (bc T.toDomSeq x) w) = ofs (τ.map (bc T.toDomSeq x)) (w ∘ τ.σ.symm) ∧
        τ.CorrAt U U' (ofs (bc T.toDomSeq x) w) ∧
        SFBounds.Wf T' U' (bc T'.toDomSeq (τ.map x)) (ofs (bc T'.toDomSeq (τ.map x)) (w ∘ τ.σ.symm)) =
          SFBounds.Wf T U (bc T.toDomSeq x) (ofs (bc T.toDomSeq x) w) := by
  set j' := T.toDomSeq.sc x with hj'
  have hodd : 2 * half T.L j' + 1 = T.L ^ j' := two_half_add_one T.L_odd _
  have hR0 : (0 : ℤ) ≤ (radW (SequenceAverages.hS T) j' : ℤ) := by positivity
  have hhalf : 2 * (half T.L j' : ℤ) < (SequenceAverages.N0 T : ℤ) := by omega
  set b : Site (SequenceAverages.N0 T) := bc T.toDomSeq x with hb
  have hbcen : b = cen T.L j' x := rfl
  set o : Fin 4 → ℤ := fun i => (b i - x i).valMinAbs with ho
  have hob : ∀ i, |o i| ≤ (half T.L j' : ℤ) := fun i => by
    show |(b i - x i).valMinAbs| ≤ _
    rw [hbcen]
    exact abs_vma_cen_sub T.L j' hodd hhalf x i
  have hbco : b = ofs x o := ofs_vma x b
  have hoR : ∀ i, |o i| ≤ (R : ℤ) := fun i => by have := hob i; omega
  have hbcX : b ∈ X := by rw [hbco]; exact (hbox o hoR).1
  have hbc : bc T'.toDomSeq (τ.map x) = τ.map b := by
    show cen T'.L (T'.toDomSeq.sc (τ.map x)) (τ.map x) = τ.map (cen T.L j' x)
    rw [hsc, hL]
    refine (τ.map_cen (pow_dvd_pow _ hscn) ?_ ?_ hhalf hodd hx hbcX).symm
    · have h1 : j' ≤ T.k := T.toDomSeq.sc_le x
      rw [SequenceAverages.N0_eq]
      exact Dvd.dvd.mul_left (pow_dvd_pow _ (by omega)) _
    · have h1 : j' ≤ T.k := T.toDomSeq.sc_le x
      rw [SequenceAverages.N0_eq, hL]
      exact Dvd.dvd.mul_left (pow_dvd_pow _ (by omega)) _
  have hob2 : ∀ w : Fin 4 → ℤ, (∀ i, |w i| ≤ (R : ℤ) - half T.L j') → ∀ i, |(o + w) i| ≤ (R : ℤ) :=
    fun w hw i => by
      rw [Pi.add_apply]
      have := hob i
      have := hw i
      exact (abs_add_le _ _).trans (by omega)
  have hboxb : ∀ w : Fin 4 → ℤ, (∀ i, |w i| ≤ (R : ℤ) - half T.L j') →
      ofs b w ∈ X ∧ τ.CorrAt U U' (ofs b w) := fun w hw => by
    rw [hbco, ofs_ofs]
    exact hbox (o + w) (hob2 w hw)
  have hsmb : ∀ w : Fin 4 → ℤ, (∀ i, |w i| ≤ (R : ℤ) - half T.L j') →
      (∀ i, 2 * |w i| < (SequenceAverages.N0 T : ℤ)) ∧ ∀ i, 2 * |w i| < (SequenceAverages.N0 T' : ℤ) := fun w hw =>
    ⟨fun i => by have := hw i; have := abs_nonneg (w i); omega,
      fun i => by have := hw i; have := abs_nonneg (w i); omega⟩
  have hA : AgreeP τ.σ U U' b (τ.map b) (radW (SequenceAverages.hS T) j') :=
    τ.agreeP_of_box hbcX (fun w hw => hboxb w fun i => by have := hw i; omega) (by omega) (by omega)
  have hscb : T.toDomSeq.sc b = j' := sc_bc _ x
  have hlat : InLat T.L (T.toDomSeq.sc b) b := inLat_bc (S := T.toDomSeq) x
  have hkb : T.toDomSeq.sc b ≤ T.k := T.toDomSeq.sc_le b
  have hkb' : T.toDomSeq.sc b ≤ T'.k := by rw [hk]; exact hkb
  have hA' : AgreeP τ.σ U U' b (τ.map b) (radW (SequenceAverages.hS T) (T.toDomSeq.sc b)) := by
    rw [hscb]; exact hA
  have hscy : T'.toDomSeq.sc (bc T'.toDomSeq (τ.map x)) = T.toDomSeq.sc b :=
    (sc_bc _ _).trans (hsc.trans hscb.symm)
  have hlaty := inLat_bc (S := T'.toDomSeq) (τ.map x)
  have hAy : AgreeP τ.σ U U' b (bc T'.toDomSeq (τ.map x)) (radW (SequenceAverages.hS T) (T.toDomSeq.sc b)) :=
    fun w hw μ => (congrArg (U' (τ.σ μ)) (congrArg (fun a => ofs a (w ∘ τ.σ.symm)) hbc)).trans (hA' w hw μ)
  have hgb : τ.σ = 1 ∨ ∀ w : Fin 4 → ℤ, (∀ i, |w i| ≤ (half T.L (T.toDomSeq.sc b) : ℤ)) →
      SGood T U (ofs b w) (T.toDomSeq.sc b) := by
    refine or_iff_not_imp_left.2 fun hσ w hw => ?_
    rw [hscb] at hw ⊢
    exact (((hboxb w fun i => (hw i).trans (by omega)).2.2).resolve_left hσ).sgood
      ((sc_ofs_bc T.toDomSeq x w hw).symm.le.trans (Nat.le_succ _))
      fun l hl v hv => by
        have h4 : (radL (SequenceAverages.hS T) l (4 * SequenceAverages.hS T + 1) : ℤ) ≤ (radW (SequenceAverages.hS T) j' : ℤ) := by
          exact_mod_cast radL_le_radW _ hl
        rw [ofs_ofs]
        refine (hboxb _ fun i => ?_).1
        have h1 := abs_add_le (w i) (v i)
        have h2 := hw i
        have h3 := hv i
        rw [Pi.add_apply]
        omega
  have hWx : SFBounds.Wf T' U' (bc T'.toDomSeq (τ.map x)) (τ.map x) = SFBounds.Wf T U b x :=
    Wf_agreeP T T' hL U U' hscy hkb hkb' hlat hlaty
      (fun ν => (congrArg (fun t => (τ.map x (τ.σ ν) - t).valMinAbs) (congrFun hbc (τ.σ ν))).trans
        (τ.valMinAbs_sub hx hbcX ν)) hAy hgb
  refine ⟨hbcX, hbc, hWx, fun w hw => ?_⟩
  have hw' : ∀ i, |w i| ≤ (R : ℤ) - half T.L j' := fun i => by have := hw i; omega
  have hz := hboxb w hw'
  refine ⟨hz.1, τ.map_ofs hbcX hz.1 (hsmb w hw').1 (hsmb w hw').2, hz.2, ?_⟩
  exact Wf_agreeP T T' hL U U' hscy hkb hkb' hlat hlaty
    (fun ν => (vma_ofs_sub _ (w ∘ τ.σ.symm) (fun i => (hsmb w hw').2 _) (τ.σ ν)).trans
      ((congrArg w (τ.σ.symm_apply_apply ν)).trans (vma_ofs_sub _ w (hsmb w hw').1 ν).symm)) hAy hgb

/-- **`Q'^*R` at matching sites**: it reads the argument at the block centre. -/
theorem GridMap.Qsd_pt [NeZero N] (τ : GridMap T T' n X) (hk : T'.k = T.k) (hL : T'.L = T.L)
    (U : Config N (SequenceAverages.N0 T)) (U' : Config N (SequenceAverages.N0 T'))
    (f : Site (SequenceAverages.N0 T) → Matrix (Fin N) (Fin N) ℂ)
    (f' : Site (SequenceAverages.N0 T') → Matrix (Fin N) (Fin N) ℂ)
    {x : Site (SequenceAverages.N0 T)} (hx : x ∈ X)
    (hsc : T'.toDomSeq.sc (τ.map x) = T.toDomSeq.sc x)
    (hscn : T.toDomSeq.sc x ≤ T.mM + n + 1) (R : ℕ)
    (hbox : ∀ w : Fin 4 → ℤ, (∀ i, |w i| ≤ (R : ℤ)) → ofs x w ∈ X ∧ τ.CorrAt U U' (ofs x w))
    (hR : 2 * (half T.L (T.toDomSeq.sc x) : ℤ) +
      (radW (SequenceAverages.hS T) (T.toDomSeq.sc x) : ℤ) + 1 ≤ (R : ℤ))
    (hRN : 4 * (R : ℤ) < (SequenceAverages.N0 T : ℤ)) (hRN' : 4 * (R : ℤ) < (SequenceAverages.N0 T' : ℤ))
    (hf : f' (τ.map (bc T.toDomSeq x)) = f (bc T.toDomSeq x)) :
    Qsd T' U' f' (τ.map x) = Qsd T U f x := by
  obtain ⟨-, hbc, hWx, -⟩ := τ.block_agree hk hL U U' hx hsc hscn R hbox hR hRN hRN'
  rw [Qsd_apply, Qsd_apply, hWx, hbc, hf]

/-- **`Q'` at matching sites**: it reads the argument on the block. -/
theorem GridMap.Qd_pt [NeZero N] (τ : GridMap T T' n X) (hk : T'.k = T.k) (hL : T'.L = T.L)
    (U : Config N (SequenceAverages.N0 T)) (U' : Config N (SequenceAverages.N0 T'))
    (g : Site (SequenceAverages.N0 T) → Matrix (Fin N) (Fin N) ℂ)
    (g' : Site (SequenceAverages.N0 T') → Matrix (Fin N) (Fin N) ℂ)
    {y : Site (SequenceAverages.N0 T)} (hy : y ∈ X)
    (hsc : T'.toDomSeq.sc (τ.map y) = T.toDomSeq.sc y)
    (hscn : T.toDomSeq.sc y ≤ T.mM + n + 1) (R : ℕ)
    (hbox : ∀ w : Fin 4 → ℤ, (∀ i, |w i| ≤ (R : ℤ)) → ofs y w ∈ X ∧ τ.CorrAt U U' (ofs y w))
    (hR : 2 * (half T.L (T.toDomSeq.sc y) : ℤ) +
      (radW (SequenceAverages.hS T) (T.toDomSeq.sc y) : ℤ) + 1 ≤ (R : ℤ))
    (hRN : 4 * (R : ℤ) < (SequenceAverages.N0 T : ℤ)) (hRN' : 4 * (R : ℤ) < (SequenceAverages.N0 T' : ℤ))
    (hg : ∀ w : Fin 4 → ℤ, (∀ i, |w i| ≤ (half T.L (T.toDomSeq.sc y) : ℤ)) →
      g' (τ.map (ofs (bc T.toDomSeq y) w)) = g (ofs (bc T.toDomSeq y) w)) :
    Qd T' U' g' (τ.map y) = Qd T U g y := by
  classical
  obtain ⟨hbX, hbc, -, hblk⟩ := τ.block_agree hk hL U U' hy hsc hscn R hbox hR hRN hRN'
  rw [Qd_apply, Qd_apply]
  have hiff : τ.map y ∈ detB T'.toDomSeq ↔ y ∈ detB T.toDomSeq := by
    rw [mem_detB_iff_bc, mem_detB_iff_bc, hbc]
    exact ⟨fun h => τ.injOn hbX hy h, fun h => by rw [h]⟩
  by_cases hyB : y ∈ detB T.toDomSeq
  · have hyb : bc T.toDomSeq y = y := (mem_detB_iff_bc _ y).1 hyB
    have hyb' : bc T'.toDomSeq (τ.map y) = τ.map y := by rw [hbc, hyb]
    rw [ite_eq_left_of_eq_true _ _ (eq_true (hiff.2 hyB)), ite_eq_left_of_eq_true _ _ (eq_true hyB)]
    refine avgW_agreeP τ.σ _ _ _ _ g g' y (τ.map y) hL hsc (fun v hv => ?_) (fun v hv => ?_)
    · have h := (hblk v hv).2.2.2
      rw [hyb', hyb] at h
      exact h
    · have h1 := (hblk v hv).2.1
      have h2 := hg v hv
      rw [hyb] at h1 h2
      rw [← h1]
      exact h2
  · rw [ite_eq_right_of_eq_false _ _ (eq_false (fun h => hyB (hiff.1 h))), ite_eq_right_of_eq_false _ _ (eq_false hyB)]

end Blocks

/-- **The distance of a fine site from the centre of a cube is at most `A + 1/2` units** if its offsets from the site
below the centre are at most `A`. -/
lemma dist_cubeC_le_of_vma {T : SeqDom} {hM : 12 ≤ T.L ^ T.mM} {hR : 12 * T.L ≤ T.R}
    (q : (WalkBridge.toScales T hM hR).Idx) {z : Site (SequenceAverages.N0 T)} {A : ℤ}
    (hz : ∀ i, |(z i - ciSite q i).valMinAbs| ≤ A) :
    dist (T.ef z) (WalkLocal.cubeC hM hR (q := q)) ≤ ((A : ℝ) + 1 / 2) * eta T.L T.k := by
  have heta := eta_pos (k := T.k) T.Lpos
  have hA : (0 : ℝ) ≤ A := by have := hz 0; exact_mod_cast (abs_nonneg _).trans this
  rw [dist_eq_norm]
  refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun μ => ?_
  rw [Pi.sub_apply, WalkLocal.cubeC_eq, WalkLocal.norm_site_sub_half, ← ciSite_apply]
  refine mul_le_mul_of_nonneg_right ?_ heta.le
  have h1 : |(((z μ - ciSite q μ).valMinAbs : ℤ) : ℝ)| ≤ A := by exact_mod_cast hz μ
  have h2 := abs_sub (((z μ - ciSite q μ).valMinAbs : ℤ) : ℝ) (1 / 2)
  rw [abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)] at h2
  linarith

namespace WGrid

open WalkBridge RetainedUnit CompressedInverse

variable (G : WGrid)

/-- `5L^{m_w+j} + 1 ≤ R_d(j)`, `j` the level of the cube. -/
lemma P5_le_Rd {U : Config N (SequenceAverages.N0 G.T)} {U' : Config N (SequenceAverages.N0 G.T')}
    {q : Cube G.T G.hM G.hR} (hq : G.CubeOK U U' q) :
    5 * ((G.S.L ^ (G.mw + (q.1 : ℕ)) : ℕ) : ℤ) + 1 ≤ (G.Rd q.1 : ℤ) := by
  have hqn := hq.2.2.1
  have h := G.hRd q (G.hjT hq) hqn
  have he := eta_pos (k := G.S.k) G.S.Lpos
  have hsp : ∀ l, 0 ≤ sp G.S.L G.S.k l := fun l => (sp_pos (k := G.S.k) G.S.Lpos l).le
  have hρ : 5 * ((G.S.L ^ (G.mw + (q.1 : ℕ)) : ℕ) : ℝ) * eta G.S.L G.S.k ≤
      (cubeSpec G.T G.e G.m' 0 G.hme G.heM q.1 (G.hjT hq) (cubeC G.hM G.hR (q := q))).ρ 0 := by
    show _ ≤ (5 + ((0 : ℕ) : ℝ)) * (((G.S.L ^ G.mw : ℕ) : ℝ) * sp G.S.L G.S.k q.1) +
      2 * ((G.S.L ^ G.e : ℕ) : ℝ) * ∑ l ∈ Finset.Ico 0 (q.1 : ℕ), sp G.S.L G.S.k l
    have e1 : 5 * ((G.S.L ^ (G.mw + (q.1 : ℕ)) : ℕ) : ℝ) * eta G.S.L G.S.k =
        5 * (((G.S.L ^ G.mw : ℕ) : ℝ) * sp G.S.L G.S.k q.1) := by
      unfold sp; push_cast; ring
    have : 0 ≤ 2 * ((G.S.L ^ G.e : ℕ) : ℝ) * ∑ l ∈ Finset.Ico 0 (q.1 : ℕ), sp G.S.L G.S.k l := by
      have := Finset.sum_nonneg (fun l (_ : l ∈ Finset.Ico 0 (q.1 : ℕ)) => hsp l)
      positivity
    rw [e1, Nat.cast_zero, add_zero]
    linarith
  have h2 : (5 * ((G.S.L ^ (G.mw + (q.1 : ℕ)) : ℕ) : ℝ) + 1) * eta G.S.L G.S.k ≤
      (G.Rd q.1 : ℝ) * eta G.S.L G.S.k := by
    have : (cubeSpec G.T G.e G.m' 0 G.hme G.heM q.1 (G.hjT hq) (cubeC G.hM G.hR (q := q))).ρ 0 +
        eta G.S.L G.S.k ≤ G.Rd q.1 * eta G.S.L G.S.k := h
    nlinarith
  have h3 := le_of_mul_le_mul_right h2 he
  exact_mod_cast h3

/-- The sites within `R_d` of the centre of a cube with `CubeOK`: their boxes of the radius `R` lie in `X`, with the
configurations related. -/
lemma box_of_near {U : Config N (SequenceAverages.N0 G.T)} {U' : Config N (SequenceAverages.N0 G.T')}
    {q : Cube G.T G.hM G.hR} (hq : G.CubeOK U U' q) {z : Site (SequenceAverages.N0 G.T)}
    (hz : ∀ i, |(z i - ciSite q i).valMinAbs| ≤ (G.Rd q.1 : ℤ)) :
    ∀ w : Fin 4 → ℤ, (∀ i, |w i| ≤ (G.R q.1 : ℤ)) → ofs z w ∈ G.X ∧
      G.τ.CorrAt U U' (ofs z w) := by
  obtain ⟨-, -, hqn, -, -, hbig⟩ := hq
  intro w hw
  have e : ofs z w = ofs (ciSite q) ((fun μ => (z μ - ciSite q μ).valMinAbs) + w) := by
    conv_lhs => rw [ofs_vma (ciSite q) z]
    rw [ofs_ofs]
  rw [e]
  refine hbig _ fun i => ?_
  rw [Pi.add_apply]
  have h1 := hz i
  have h2 := hw i
  have h3 := G.hρB _ hqn
  exact (abs_add_le _ _).trans (by omega)

/-- **The scales at a site of `X` and at its image agree.** -/
lemma sc_X {z : Site (SequenceAverages.N0 G.T)} (hz : z ∈ G.X) :
    G.T'.toDomSeq.sc (G.τ.map z) = G.T.toDomSeq.sc z :=
  G.τ.sc_map G.hk G.hcorr hz

/-- **The sites within `ρ_B(j)` of the site below the centre of a cube with `CubeOK` have scales at most one above its
level `j`**: they lie within `10M_wa_j` of the centre (`sc_le_of_near10`). -/
lemma sc_near_le {U : Config N (SequenceAverages.N0 G.T)} {U' : Config N (SequenceAverages.N0 G.T')}
    {q : Cube G.T G.hM G.hR} (hq : G.CubeOK U U' q) {z : Site (SequenceAverages.N0 G.T)}
    (hz : ∀ i, |(z i - ciSite q i).valMinAbs| ≤ (G.ρB q.1 : ℤ)) : G.T.toDomSeq.sc z ≤ (q.1 : ℕ) + 1 := by
  have hqn := hq.2.2.1
  have h10 := G.hρB10 _ hqn
  have heta := eta_pos (k := G.S.k) G.S.Lpos
  refine sc_le_of_near10 G.hD hq.1 ?_
  have hd := dist_cubeC_le_of_vma q hz
  have hsM : sM G.T q.1 = ((G.S.L ^ (G.mw + (q.1 : ℕ)) : ℕ) : ℝ) * eta G.S.L G.S.k := by
    show ((G.S.L ^ G.mw : ℕ) : ℝ) * sp G.S.L G.S.k q.1 = _
    unfold sp; push_cast; ring
  have h10' : ((G.ρB q.1 : ℕ) : ℝ) + 1 ≤ 10 * ((G.S.L ^ (G.mw + (q.1 : ℕ)) : ℕ) : ℝ) := by exact_mod_cast h10
  rw [hsM]
  have : (((G.ρB q.1 : ℕ) : ℤ) : ℝ) = ((G.ρB q.1 : ℕ) : ℝ) := rfl
  have he : eta G.T.L G.T.k = eta G.S.L G.S.k := rfl
  rw [this, he] at hd
  have h1 : (((G.ρB q.1 : ℕ) : ℝ) + 1 / 2) * eta G.S.L G.S.k ≤
      (10 * ((G.S.L ^ (G.mw + (q.1 : ℕ)) : ℕ) : ℝ) - 1 / 2) * eta G.S.L G.S.k :=
    mul_le_mul_of_nonneg_right (by linarith) heta.le
  have h2 : (10 * ((G.S.L ^ (G.mw + (q.1 : ℕ)) : ℕ) : ℝ) - 1 / 2) * eta G.S.L G.S.k <
      10 * (((G.S.L ^ (G.mw + (q.1 : ℕ)) : ℕ) : ℝ) * eta G.S.L G.S.k) := by nlinarith
  linarith

/-- A shift of a site within `a` of the centre by at most `b` lies within `a + b`. -/
lemma near_ofs (q : Cube G.T G.hM G.hR) {x : Site (SequenceAverages.N0 G.T)} {a b : ℤ}
    (hx : ∀ i, |(x i - ciSite q i).valMinAbs| ≤ a) {v : Fin 4 → ℤ} (hv : ∀ i, |v i| ≤ b)
    (hab : 2 * (a + b) < (SequenceAverages.N0 G.T : ℤ)) :
    ∀ i, |((ofs x v) i - ciSite q i).valMinAbs| ≤ a + b := by
  have e : ofs x v = ofs (ciSite q) ((fun μ => (x μ - ciSite q μ).valMinAbs) + v) := by
    conv_lhs => rw [ofs_vma (ciSite q) x]
    rw [ofs_ofs]
  have hw : ∀ j, |((fun μ => (x μ - ciSite q μ).valMinAbs) + v) j| ≤ a + b := fun j => by
    rw [Pi.add_apply]
    have := hx j
    have := hv j
    exact (abs_add_le _ _).trans (by omega)
  intro i
  rw [e, vma_ofs_sub _ _ (fun j => by have := hw j; omega) i]
  exact hw i

/-- The block centre of a site is within `half L j(z)` of it. -/
lemma bc_ofs (z : Site (SequenceAverages.N0 G.T)) :
    bc G.T.toDomSeq z = ofs z (fun i => (bc G.T.toDomSeq z i - z i).valMinAbs) ∧
      ∀ i, |(bc G.T.toDomSeq z i - z i).valMinAbs| ≤ (half G.S.L (G.T.toDomSeq.sc z) : ℤ) := by
  refine ⟨ofs_vma z _, fun i => ?_⟩
  have hscn : G.T.toDomSeq.sc z ≤ G.n := walkSeq_sc_le G.S G.mw G.hmw G.hC z
  have hN := G.hsm40
  have hLn : G.S.L ^ (G.T.toDomSeq.sc z) ≤ G.S.L ^ (G.mw + G.n) := Nat.pow_le_pow_right G.S.Lpos (by omega)
  have hodd : 2 * half G.S.L (G.T.toDomSeq.sc z) + 1 = G.S.L ^ (G.T.toDomSeq.sc z) := two_half_add_one G.S.L_odd _
  have hhalf : 2 * (half G.T.L (G.T.toDomSeq.sc z) : ℤ) < (SequenceAverages.N0 G.T : ℤ) := by
    have : (2 * half G.S.L (G.T.toDomSeq.sc z) : ℕ) < SequenceAverages.N0 G.T := by
      show _ < SequenceAverages.N0 (walkSeq G.S G.n G.mw G.hmw G.hC)
      omega
    exact_mod_cast this
  exact abs_vma_cen_sub G.T.L (G.T.toDomSeq.sc z) (two_half_add_one G.T.L_odd _) hhalf z i

end WGrid

namespace WGrid

open WalkBridge RetainedUnit CompressedInverse

variable (G : WGrid)

/-- **`Q'^*R` at the sites within `R_d` of the centre** of a cube with `CubeOK`, applied to the transport on `X`. -/
theorem Qsd_near [NeZero N] {U : Config N (SequenceAverages.N0 G.T)} {U' : Config N (SequenceAverages.N0 G.T')}
    {q : Cube G.T G.hM G.hR} (hq : G.CubeOK U U' q) (f : Site (SequenceAverages.N0 G.T) → Matrix (Fin N) (Fin N) ℂ)
    {x : Site (SequenceAverages.N0 G.T)} (hx : ∀ i, |(x i - ciSite q i).valMinAbs| ≤ (G.Rd q.1 : ℤ)) :
    Qsd G.T' U' (G.τ.transportL G.X f) (G.τ.map x) = Qsd G.T U f x := by
  have hqn := hq.2.2.1
  have hbox := G.box_of_near hq hx
  have hR0 : (0 : ℤ) ≤ (G.R q.1 : ℤ) := by positivity
  have hxX : x ∈ G.X := by
    have := (hbox 0 fun i => by simp only [Pi.zero_apply, abs_zero]; exact hR0).1
    rwa [ofs_zero] at this
  have hsce := G.sc_X hxX
  have hρB := G.hρB _ hqn
  have hscl := G.sc_near_le hq fun i => (hx i).trans (by omega)
  have hscn := walkSeq_sc_le G.S G.mw G.hmw G.hC x
  have hNB := G.hNB _ hqn
  have hNB' := G.hNB' _ hqn
  have hRn := G.hRR _ hqn _ hscl
  obtain ⟨hbX, -⟩ := G.τ.block_agree G.hk G.hL U U' hxX hsce (by omega) (G.R q.1) hbox hRn (by omega) (by omega)
  exact G.τ.Qsd_pt G.hk G.hL U U' f _ hxX hsce (by omega) (G.R q.1) hbox hRn (by omega) (by omega)
    (G.τ.transportL_map_mem f hbX hbX)

/-- **`Q'` commutes with the transport on `X`** on the functions which vanish outside the distance `2L^{m_w+n}` of the
centre of a cube with `CubeOK`. -/
theorem Qd_transport [NeZero N] {U : Config N (SequenceAverages.N0 G.T)}
    {U' : Config N (SequenceAverages.N0 G.T')} {q : Cube G.T G.hM G.hR} (hq : G.CubeOK U U' q)
    (g : Site (SequenceAverages.N0 G.T) → Matrix (Fin N) (Fin N) ℂ)
    (hg : ∀ x, g x ≠ 0 → ∀ i, |(x i - ciSite q i).valMinAbs| ≤ 2 * ((G.S.L ^ (G.mw + (q.1 : ℕ)) : ℕ) : ℤ)) :
    Qd G.T' U' (G.τ.transportL G.X g) = G.τ.transportL G.X (Qd G.T U g) := by
  have hqn := hq.2.2.1
  have h5 := G.P5_le_Rd hq
  have hL1 : (1 : ℤ) ≤ ((G.S.L ^ (G.mw + (q.1 : ℕ)) : ℕ) : ℤ) := by exact_mod_cast Nat.one_le_pow _ _ G.S.Lpos
  have hPn : G.S.L ^ (G.mw + (q.1 : ℕ)) ≤ G.S.L ^ (G.mw + G.n) := Nat.pow_le_pow_right G.S.Lpos (by omega)
  have hNz : (40 : ℤ) * ((G.S.L ^ (G.mw + (q.1 : ℕ)) : ℕ) : ℤ) < (SequenceAverages.N0 G.T : ℤ) := by
    have := G.hsm40
    have h : 40 * G.S.L ^ (G.mw + (q.1 : ℕ)) < SequenceAverages.N0 G.T := by
      show 40 * G.S.L ^ (G.mw + (q.1 : ℕ)) < SequenceAverages.N0 (walkSeq G.S G.n G.mw G.hmw G.hC); omega
    exact_mod_cast h
  have hR0 : (0 : ℤ) ≤ (G.R q.1 : ℤ) := by positivity
  have hρB := G.hρB _ hqn
  have hNB := G.hNB _ hqn
  have hNB' := G.hNB' _ hqn
  have hhalf : ∀ j, j ≤ (q.1 : ℕ) + 1 → (half G.S.L j : ℤ) ≤ ((G.S.L ^ (G.mw + (q.1 : ℕ)) : ℕ) : ℤ) := by
    intro j hj
    have hodd := two_half_add_one G.S.L_odd j
    have h1 : G.S.L ^ j ≤ G.S.L ^ ((q.1 : ℕ) + 1) := Nat.pow_le_pow_right G.S.Lpos hj
    have h2 : G.S.L ^ ((q.1 : ℕ) + 1) ≤ G.S.L ^ (G.mw + (q.1 : ℕ)) :=
      Nat.pow_le_pow_right G.S.Lpos (by have h := G.heM; have h' : G.e + 1 ≤ G.mw := h; show (q.1 : ℕ) + 1 ≤ G.mw + (q.1 : ℕ); omega)
    have : half G.S.L j ≤ G.S.L ^ (G.mw + (q.1 : ℕ)) := by omega
    exact_mod_cast this
  -- the sites within `R_d`: in `X`, with their block data carried
  have hnear : ∀ z : Site (SequenceAverages.N0 G.T), (∀ i, |(z i - ciSite q i).valMinAbs| ≤ (G.Rd q.1 : ℤ)) →
      z ∈ G.X ∧ G.T'.toDomSeq.sc (G.τ.map z) = G.T.toDomSeq.sc z ∧ G.T.toDomSeq.sc z ≤ (q.1 : ℕ) + 1 :=
    fun z hz => by
    have hzX : z ∈ G.X := by
      have := (G.box_of_near hq hz 0 fun i => by simp only [Pi.zero_apply, abs_zero]; exact hR0).1
      rwa [ofs_zero] at this
    exact ⟨hzX, G.sc_X hzX, G.sc_near_le hq fun i => (hz i).trans (by omega)⟩
  have hblock : ∀ z : Site (SequenceAverages.N0 G.T), (∀ i, |(z i - ciSite q i).valMinAbs| ≤ (G.Rd q.1 : ℤ)) →
      bc G.T.toDomSeq z ∈ G.X ∧ bc G.T'.toDomSeq (G.τ.map z) = G.τ.map (bc G.T.toDomSeq z) ∧
      ∀ w : Fin 4 → ℤ, (∀ i, |w i| ≤ (half G.T.L (G.T.toDomSeq.sc z) : ℤ)) →
        ofs (bc G.T.toDomSeq z) w ∈ G.X := fun z hz => by
    obtain ⟨hzX, hsce, hscl⟩ := hnear z hz
    have hscn := walkSeq_sc_le G.S G.mw G.hmw G.hC z
    obtain ⟨hbX, hbc, -, hblk⟩ := G.τ.block_agree G.hk G.hL U U' hzX hsce (by omega)
      (G.R q.1) (G.box_of_near hq hz) (G.hRR _ hqn _ hscl) (by omega) (by omega)
    exact ⟨hbX, hbc, fun w hw => (hblk w hw).1⟩
  -- the block centre of a site within `2P` lies within `3P`
  have hbc3 : ∀ x : Site (SequenceAverages.N0 G.T),
      (∀ i, |(x i - ciSite q i).valMinAbs| ≤ 2 * ((G.S.L ^ (G.mw + (q.1 : ℕ)) : ℕ) : ℤ)) →
      ∀ i, |((bc G.T.toDomSeq x) i - ciSite q i).valMinAbs| ≤ 3 * ((G.S.L ^ (G.mw + (q.1 : ℕ)) : ℕ) : ℤ) := by
    intro x hx
    obtain ⟨-, -, hxl⟩ := hnear x fun i => (hx i).trans (by omega)
    obtain ⟨e, hb⟩ := G.bc_ofs x
    have hb' : ∀ i, |(bc G.T.toDomSeq x i - x i).valMinAbs| ≤ ((G.S.L ^ (G.mw + (q.1 : ℕ)) : ℕ) : ℤ) :=
      fun i => (hb i).trans (hhalf _ hxl)
    rw [e]
    have := G.near_ofs q hx hb' (by omega)
    intro i
    exact (this i).trans (by omega)
  funext y'
  by_cases hy : ∃ z : Site (SequenceAverages.N0 G.T),
      (∀ i, |(z i - ciSite q i).valMinAbs| ≤ 3 * ((G.S.L ^ (G.mw + (q.1 : ℕ)) : ℕ) : ℤ)) ∧ G.τ.map z = y'
  · obtain ⟨z, hz, rfl⟩ := hy
    have hzR : ∀ i, |(z i - ciSite q i).valMinAbs| ≤ (G.Rd q.1 : ℤ) := fun i => (hz i).trans (by omega)
    obtain ⟨hzX, hsce, hscl⟩ := hnear z hzR
    have hscn := walkSeq_sc_le G.S G.mw G.hmw G.hC z
    obtain ⟨-, -, hblk⟩ := hblock z hzR
    rw [G.τ.transportL_map_mem _ hzX hzX]
    exact G.τ.Qd_pt G.hk G.hL U U' g _ hzX hsce (by omega) (G.R q.1) (G.box_of_near hq hzR)
      (G.hRR _ hqn _ hscl) (by omega) (by omega) fun w hw => G.τ.transportL_map_mem g (hblk w hw) (hblk w hw)
  · -- off the images of the sites within `3P` the left side vanishes
    have hL0 : Qd G.T' U' (G.τ.transportL G.X g) y' = 0 := by
      rw [Qd_apply]
      split_ifs with hyB
      · rw [avgW_blk _ _ hyB]
        refine smul_eq_zero_of_right _ (Finset.sum_eq_zero fun x hx => ?_)
        by_contra hne
        have hJ : G.τ.transportL G.X g x ≠ 0 := fun h0 => hne (by rw [h0]; simp [Ad])
        have hex : ∃ z, z ∈ G.X ∩ G.X ∧ G.τ.map z = x := by
          by_contra hn
          exact hJ (G.τ.transportL_nmem g hn)
        obtain ⟨z, ⟨hzX, -⟩, rfl⟩ := hex
        have hgz : g z ≠ 0 := by rwa [G.τ.transportL_map_mem g hzX hzX] at hJ
        have hz2 := hg z hgz
        have hbc' := WalkLocal.bc_of_mem_blk _ hyB hx
        obtain ⟨-, hbc, -⟩ := hblock z fun i => (hz2 i).trans (by omega)
        exact hy ⟨bc G.T.toDomSeq z, hbc3 z hz2, by rw [← hbc, hbc']⟩
      · rfl
    rw [hL0]
    by_cases hy' : ∃ x, x ∈ G.X ∩ G.X ∧ G.τ.map x = y'
    · obtain ⟨z, ⟨hzX, -⟩, rfl⟩ := hy'
      rw [G.τ.transportL_map_mem _ hzX hzX, Qd_apply]
      split_ifs with hzB
      · rw [avgW_blk _ _ hzB]
        refine (smul_eq_zero_of_right _ (Finset.sum_eq_zero fun x hx => ?_)).symm
        by_contra hne
        have hgx : g x ≠ 0 := fun h0 => hne (by rw [h0]; simp [Ad])
        have hbcx := WalkLocal.bc_of_mem_blk _ hzB hx
        exact hy ⟨z, by rw [← hbcx]; exact hbc3 x (hg x hgx), rfl⟩
      · rfl
    · rw [G.τ.transportL_nmem _ hy']

end WGrid

end GridMaps
end CoreLean
