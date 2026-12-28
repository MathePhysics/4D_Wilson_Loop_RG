module

public import CoreLean.GridQ
public import CoreLean.GridHess

@[expose] public section

/-! # The blocks of the local sequences of the cubes under grid maps

The block centre, the transports from it and the averages `Q'`, `Q'^*` of the local sequences `D`, `D'` of two settings
(the local sequences of a cube and of its image) at matching sites whose scales agree: the statements of `GridQ` with the
local sequences in place of the walk sequences (`GridMap.local_block_agree`, `GridMap.local_Qsd_pt`,
`GridMap.local_Qd_pt`). -/

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace GridMaps

open Lattices WalkLocal WalkFamilies LatticePaths SmallFieldDecay SmallFieldBlocks Blocks

variable {N : ℕ}

section LocalBlocks

variable {T T' : SeqDom} {n : ℕ} {X : Set (Site (SequenceAverages.N0 T))}

/-- **The block of a site under a grid map**: at a site whose box of the radius `R` lies in `X` with the configurations
related, `τ` carries the block centre, the transports from it to the site and to the points of the block, and the
offsets in the block. -/
theorem GridMap.local_block_agree (τ : GridMap T T' n X) (hk : T'.k = T.k) (hL : T'.L = T.L) (D : LocalSpec T) (D' : LocalSpec T')
    (U : Config N (SequenceAverages.N0 T)) (U' : Config N (SequenceAverages.N0 T'))
    {x : Site (SequenceAverages.N0 T)} (hx : x ∈ X)
    (hsc : (D'.toSeqDom).toDomSeq.sc (τ.map x) = (D.toSeqDom).toDomSeq.sc x)
    (hscn : (D.toSeqDom).toDomSeq.sc x ≤ T.mM + n + 1) (R : ℕ)
    (hscT : ∀ z, (D.toSeqDom).toDomSeq.sc z ≤ T.toDomSeq.sc z)
    (hbox : ∀ w : Fin 4 → ℤ, (∀ i, |w i| ≤ (R : ℤ)) → ofs x w ∈ X ∧ τ.CorrAt U U' (ofs x w))
    (hR : 2 * (half T.L ((D.toSeqDom).toDomSeq.sc x) : ℤ) +
      (radW (SequenceAverages.hS T) ((D.toSeqDom).toDomSeq.sc x) : ℤ) + 1 ≤ (R : ℤ))
    (hRN : 4 * (R : ℤ) < (SequenceAverages.N0 T : ℤ)) (hRN' : 4 * (R : ℤ) < (SequenceAverages.N0 T' : ℤ)) :
    bc (D.toSeqDom).toDomSeq x ∈ X ∧ bc (D'.toSeqDom).toDomSeq (τ.map x) = τ.map (bc (D.toSeqDom).toDomSeq x) ∧
      SFBounds.Wf D'.toSeqDom U' (bc (D'.toSeqDom).toDomSeq (τ.map x)) (τ.map x) = SFBounds.Wf D.toSeqDom U (bc (D.toSeqDom).toDomSeq x) x ∧
      ∀ w : Fin 4 → ℤ, (∀ i, |w i| ≤ (half T.L ((D.toSeqDom).toDomSeq.sc x) : ℤ)) →
        ofs (bc (D.toSeqDom).toDomSeq x) w ∈ X ∧
        τ.map (ofs (bc (D.toSeqDom).toDomSeq x) w) = ofs (τ.map (bc (D.toSeqDom).toDomSeq x)) (w ∘ τ.σ.symm) ∧
        τ.CorrAt U U' (ofs (bc (D.toSeqDom).toDomSeq x) w) ∧
        SFBounds.Wf D'.toSeqDom U' (bc (D'.toSeqDom).toDomSeq (τ.map x))
            (ofs (bc (D'.toSeqDom).toDomSeq (τ.map x)) (w ∘ τ.σ.symm)) =
          SFBounds.Wf D.toSeqDom U (bc (D.toSeqDom).toDomSeq x) (ofs (bc (D.toSeqDom).toDomSeq x) w) := by
  set j' := (D.toSeqDom).toDomSeq.sc x with hj'
  have hodd : 2 * half T.L j' + 1 = T.L ^ j' := two_half_add_one T.L_odd _
  have hR0 : (0 : ℤ) ≤ (radW (SequenceAverages.hS T) j' : ℤ) := by positivity
  have hhalf : 2 * (half T.L j' : ℤ) < (SequenceAverages.N0 T : ℤ) := by omega
  set b : Site (SequenceAverages.N0 T) := bc (D.toSeqDom).toDomSeq x with hb
  have hbcen : b = cen T.L j' x := rfl
  set o : Fin 4 → ℤ := fun i => (b i - x i).valMinAbs with ho
  have hob : ∀ i, |o i| ≤ (half T.L j' : ℤ) := fun i => by
    show |(b i - x i).valMinAbs| ≤ _
    rw [hbcen]
    exact abs_vma_cen_sub T.L j' hodd hhalf x i
  have hbco : b = ofs x o := ofs_vma x b
  have hoR : ∀ i, |o i| ≤ (R : ℤ) := fun i => by have := hob i; omega
  have hbcX : b ∈ X := by rw [hbco]; exact (hbox o hoR).1
  have hbc : bc (D'.toSeqDom).toDomSeq (τ.map x) = τ.map b := by
    show cen T'.L ((D'.toSeqDom).toDomSeq.sc (τ.map x)) (τ.map x) = τ.map (cen T.L j' x)
    rw [hsc, hL]
    refine (τ.map_cen (pow_dvd_pow _ hscn) ?_ ?_ hhalf hodd hx hbcX).symm
    · have h1 : j' ≤ T.k := (D.toSeqDom).toDomSeq.sc_le x
      rw [SequenceAverages.N0_eq]
      exact Dvd.dvd.mul_left (pow_dvd_pow _ (by omega)) _
    · have h1 : j' ≤ T.k := (D.toSeqDom).toDomSeq.sc_le x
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
  have hscb : (D.toSeqDom).toDomSeq.sc b = j' := sc_bc _ x
  have hlat : InLat T.L ((D.toSeqDom).toDomSeq.sc b) b := inLat_bc (S := (D.toSeqDom).toDomSeq) x
  have hkb : (D.toSeqDom).toDomSeq.sc b ≤ T.k := (D.toSeqDom).toDomSeq.sc_le b
  have hkb' : (D.toSeqDom).toDomSeq.sc b ≤ T'.k := by rw [hk]; exact hkb
  have hA' : AgreeP τ.σ U U' b (τ.map b) (radW (SequenceAverages.hS T) ((D.toSeqDom).toDomSeq.sc b)) := by
    rw [hscb]; exact hA
  have hscy : (D'.toSeqDom).toDomSeq.sc (bc (D'.toSeqDom).toDomSeq (τ.map x)) = (D.toSeqDom).toDomSeq.sc b :=
    (sc_bc _ _).trans (hsc.trans hscb.symm)
  have hlaty := inLat_bc (S := (D'.toSeqDom).toDomSeq) (τ.map x)
  have hAy : AgreeP τ.σ U U' b (bc (D'.toSeqDom).toDomSeq (τ.map x)) (radW (SequenceAverages.hS T) ((D.toSeqDom).toDomSeq.sc b)) :=
    fun w hw μ => (congrArg (U' (τ.σ μ)) (congrArg (fun a => ofs a (w ∘ τ.σ.symm)) hbc)).trans (hA' w hw μ)
  have hgb : τ.σ = 1 ∨ ∀ w : Fin 4 → ℤ, (∀ i, |w i| ≤ (half T.L ((D.toSeqDom).toDomSeq.sc b) : ℤ)) →
      SGood T U (ofs b w) ((D.toSeqDom).toDomSeq.sc b) := by
    refine or_iff_not_imp_left.2 fun hσ w hw => ?_
    rw [hscb] at hw ⊢
    exact (((hboxb w fun i => (hw i).trans (by omega)).2.2).resolve_left hσ).sgood
      ((sc_ofs_bc (D.toSeqDom).toDomSeq x w hw).symm.le.trans ((hscT _).trans (Nat.le_succ _)))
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
  have hWx : SFBounds.Wf D'.toSeqDom U' (bc (D'.toSeqDom).toDomSeq (τ.map x)) (τ.map x) = SFBounds.Wf D.toSeqDom U b x :=
    Wf_agreeP D.toSeqDom D'.toSeqDom hL U U' hscy hkb hkb' hlat hlaty
      (fun ν => (congrArg (fun t => (τ.map x (τ.σ ν) - t).valMinAbs) (congrFun hbc (τ.σ ν))).trans
        (τ.valMinAbs_sub hx hbcX ν)) hAy hgb
  refine ⟨hbcX, hbc, hWx, fun w hw => ?_⟩
  have hw' : ∀ i, |w i| ≤ (R : ℤ) - half T.L j' := fun i => by have := hw i; omega
  have hz := hboxb w hw'
  refine ⟨hz.1, τ.map_ofs hbcX hz.1 (hsmb w hw').1 (hsmb w hw').2, hz.2, ?_⟩
  exact Wf_agreeP D.toSeqDom D'.toSeqDom hL U U' hscy hkb hkb' hlat hlaty
    (fun ν => ((vma_ofs_sub _ (w ∘ τ.σ.symm) (fun i => (hsmb w hw').2 _) (τ.σ ν)).trans
      (congrArg w (τ.σ.symm_apply_apply ν))).trans (vma_ofs_sub _ w (hsmb w hw').1 ν).symm) hAy hgb

end LocalBlocks

/-- **`Q'` at a site through the block centre**: the average at the sites fixed by `bc`, `0` elsewhere. -/
lemma Qd_apply' [NeZero N] (S : SeqDom) (U : Config N (SequenceAverages.N0 S))
    (f : Site (SequenceAverages.N0 S) → Matrix (Fin N) (Fin N) ℂ) (y : Site (SequenceAverages.N0 S)) :
    Qd S U f y = if bc S.toDomSeq y = y then avgW S.toDomSeq (SFBounds.Wf S U) y f else 0 := by
  classical
  rw [Qd_apply]
  by_cases h : bc S.toDomSeq y = y
  · rw [ite_eq_left_of_eq_true _ _ (eq_true ((mem_detB_iff_bc _ y).2 h)), ite_eq_left_of_eq_true _ _ (eq_true h)]
  · rw [ite_eq_right_of_eq_false _ _ (eq_false fun h' => h ((mem_detB_iff_bc _ y).1 h')),
      ite_eq_right_of_eq_false _ _ (eq_false h)]

section LocalQ

variable {T T' : SeqDom} {n : ℕ} {X : Set (Site (SequenceAverages.N0 T))}

/-- **`Q'^*R` of the local sequences at matching sites.** -/
theorem GridMap.local_Qsd_pt [NeZero N] (τ : GridMap T T' n X) (hk : T'.k = T.k) (hL : T'.L = T.L)
    (D : LocalSpec T) (D' : LocalSpec T') (U : Config N (SequenceAverages.N0 T))
    (U' : Config N (SequenceAverages.N0 T')) (f : Site (SequenceAverages.N0 T) → Matrix (Fin N) (Fin N) ℂ)
    (f' : Site (SequenceAverages.N0 T') → Matrix (Fin N) (Fin N) ℂ) {x : Site (SequenceAverages.N0 T)} (hx : x ∈ X)
    (hsc : (D'.toSeqDom).toDomSeq.sc (τ.map x) = (D.toSeqDom).toDomSeq.sc x)
    (hscn : (D.toSeqDom).toDomSeq.sc x ≤ T.mM + n + 1) (R : ℕ)
    (hscT : ∀ z, (D.toSeqDom).toDomSeq.sc z ≤ T.toDomSeq.sc z)
    (hbox : ∀ w : Fin 4 → ℤ, (∀ i, |w i| ≤ (R : ℤ)) → ofs x w ∈ X ∧ τ.CorrAt U U' (ofs x w))
    (hR : 2 * (half T.L ((D.toSeqDom).toDomSeq.sc x) : ℤ) +
      (radW (SequenceAverages.hS T) ((D.toSeqDom).toDomSeq.sc x) : ℤ) + 1 ≤ (R : ℤ))
    (hRN : 4 * (R : ℤ) < (SequenceAverages.N0 T : ℤ)) (hRN' : 4 * (R : ℤ) < (SequenceAverages.N0 T' : ℤ))
    (hf : f' (τ.map (bc (D.toSeqDom).toDomSeq x)) = f (bc (D.toSeqDom).toDomSeq x)) :
    Qsd D'.toSeqDom U' f' (τ.map x) = Qsd D.toSeqDom U f x := by
  obtain ⟨-, hbc, hWx, -⟩ := τ.local_block_agree hk hL D D' U U' hx hsc hscn R hscT hbox hR hRN hRN'
  calc Qsd D'.toSeqDom U' f' (τ.map x)
      = Ad (SFBounds.Wf D'.toSeqDom U' (bc (D'.toSeqDom).toDomSeq (τ.map x)) (τ.map x))⁻¹
          (f' (bc (D'.toSeqDom).toDomSeq (τ.map x))) := Qsd_apply D'.toSeqDom U' f' (τ.map x)
    _ = Ad (SFBounds.Wf D.toSeqDom U (bc (D.toSeqDom).toDomSeq x) x)⁻¹ (f (bc (D.toSeqDom).toDomSeq x)) :=
        congrArg₂ (fun A B => Ad A⁻¹ B) hWx ((congrArg f' hbc).trans hf)
    _ = Qsd D.toSeqDom U f x := (Qsd_apply D.toSeqDom U f x).symm

/-- **`Q'` of the local sequences at matching sites.** -/
theorem GridMap.local_Qd_pt [NeZero N] (τ : GridMap T T' n X) (hk : T'.k = T.k) (hL : T'.L = T.L)
    (D : LocalSpec T) (D' : LocalSpec T') (U : Config N (SequenceAverages.N0 T))
    (U' : Config N (SequenceAverages.N0 T')) (g : Site (SequenceAverages.N0 T) → Matrix (Fin N) (Fin N) ℂ)
    (g' : Site (SequenceAverages.N0 T') → Matrix (Fin N) (Fin N) ℂ) {y : Site (SequenceAverages.N0 T)} (hy : y ∈ X)
    (hsc : (D'.toSeqDom).toDomSeq.sc (τ.map y) = (D.toSeqDom).toDomSeq.sc y)
    (hscn : (D.toSeqDom).toDomSeq.sc y ≤ T.mM + n + 1) (R : ℕ)
    (hscT : ∀ z, (D.toSeqDom).toDomSeq.sc z ≤ T.toDomSeq.sc z)
    (hbox : ∀ w : Fin 4 → ℤ, (∀ i, |w i| ≤ (R : ℤ)) → ofs y w ∈ X ∧ τ.CorrAt U U' (ofs y w))
    (hR : 2 * (half T.L ((D.toSeqDom).toDomSeq.sc y) : ℤ) +
      (radW (SequenceAverages.hS T) ((D.toSeqDom).toDomSeq.sc y) : ℤ) + 1 ≤ (R : ℤ))
    (hRN : 4 * (R : ℤ) < (SequenceAverages.N0 T : ℤ)) (hRN' : 4 * (R : ℤ) < (SequenceAverages.N0 T' : ℤ))
    (hg : ∀ w : Fin 4 → ℤ, (∀ i, |w i| ≤ (half T.L ((D.toSeqDom).toDomSeq.sc y) : ℤ)) →
      g' (τ.map (ofs (bc (D.toSeqDom).toDomSeq y) w)) = g (ofs (bc (D.toSeqDom).toDomSeq y) w)) :
    Qd D'.toSeqDom U' g' (τ.map y) = Qd D.toSeqDom U g y := by
  classical
  obtain ⟨hbX, hbc, -, hblk⟩ := τ.local_block_agree hk hL D D' U U' hy hsc hscn R hscT hbox hR hRN hRN'
  have hiff : bc (D'.toSeqDom).toDomSeq (τ.map y) = τ.map y ↔ bc (D.toSeqDom).toDomSeq y = y :=
    ⟨fun h => τ.injOn hbX hy (hbc.symm.trans h), fun h => hbc.trans (congrArg τ.map h)⟩
  refine ((Qd_apply' D'.toSeqDom U' g' (τ.map y)).trans ?_).trans (Qd_apply' D.toSeqDom U g y).symm
  by_cases hyB : bc (D.toSeqDom).toDomSeq y = y
  · rw [ite_eq_left_of_eq_true _ _ (eq_true (hiff.2 hyB)), ite_eq_left_of_eq_true _ _ (eq_true hyB)]
    refine avgW_agreeP τ.σ _ _ _ _ g g' y (τ.map y) hL hsc (fun v hv => ?_) (fun v hv => ?_)
    · have h := (hblk v hv).2.2.2
      exact (congrArg (fun z => SFBounds.Wf D'.toSeqDom U' z (ofs z (v ∘ τ.σ.symm))) (hiff.2 hyB)).symm.trans
        (h.trans (congrArg (fun z => SFBounds.Wf D.toSeqDom U z (ofs z v)) hyB))
    · have h1 := (hblk v hv).2.1
      have h2 := hg v hv
      have e : ofs (τ.map y) (v ∘ τ.σ.symm) = τ.map (ofs (bc (D.toSeqDom).toDomSeq y) v) := by
        rw [h1]; exact congrArg (fun z => ofs (τ.map z) (v ∘ τ.σ.symm)) hyB.symm
      rw [e, h2]
      exact congrArg (fun z => g (ofs z v)) hyB
  · rw [ite_eq_right_of_eq_false _ _ (eq_false fun h => hyB (hiff.1 h)), ite_eq_right_of_eq_false _ _ (eq_false hyB)]

end LocalQ

end GridMaps
end CoreLean
