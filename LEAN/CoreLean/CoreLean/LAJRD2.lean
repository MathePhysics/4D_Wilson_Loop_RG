module

public import CoreLean.LAJRD1

@[expose] public section

/-! # The scalar Green function and `R_D` of a sequence under a grid map

For the sequences `T`, `T'` of a grid map themselves (as `GridRDtrans`, `GridLocalRD` for the local sequences of a cube),
on a set `Ω ⊆ X` mapped onto `Ω'`, at the sites of which the facts `SeqFacts` hold:
* `inBD_iff_seq`: the points of `𝐁` with their blocks in `Ω` and in `Ω'` correspond (as `WGrid.inBD_iff`);
* `Gp_seq_map`: the Green function `G' = (Δ'_𝖺)^{-1}` on the `0`-forms of `Ω` is carried (`GridMap.cinv_map_F0`, the
  operators `Δ'_𝖺 = a₀^{-2}Δ'_𝖺(𝐔)` agreeing at the sites of `Ω` by `seq_DeltaS_pt_gen`);
* `RsD_transport_seq`: `J_Ω R_D = R'_D J_Ω` (`Rop_transport_seq` with `Gp_seq_map` and `Gp_supp`).
* `inBD_iff_seq`, `Gp_seq_map`, `RsD_transport_seq`. -/

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace GridMaps

open Lattices WalkLocal WalkFamilies WalkBridge PartitionUnity RetainedUnit LatticePaths SmallFieldDecay
  CompressedInverse SmallFieldBlocks Blocks

variable {N : ℕ} {T T' : SeqDom} {n : ℕ} {X : Set (Site (SequenceAverages.N0 T))}

/-- **The points of `𝐁` with their blocks in `Ω` and in `Ω'` correspond under `τ`** (see the module documentation). -/
theorem inBD_iff_seq [NeZero N] (τ : GridMap T T' n X) (hk : T'.k = T.k) (hL : T'.L = T.L)
    {U : Config N (SequenceAverages.N0 T)} {U' : Config N (SequenceAverages.N0 T')}
    {Ω : Set (Site (SequenceAverages.N0 T))} {Ω' : Set (Site (SequenceAverages.N0 T'))} (hΩX : Ω ⊆ X)
    (hΩmap : ∀ x ∈ Ω, τ.map x ∈ Ω') (hΩ' : ∀ y ∈ Ω', ∃ x ∈ Ω, τ.map x = y) (R : ℕ)
    (hRN : 4 * (R : ℤ) < (SequenceAverages.N0 T : ℤ)) (hRN' : 4 * (R : ℤ) < (SequenceAverages.N0 T' : ℤ))
    {y : Site (SequenceAverages.N0 T)} (hfac : SeqFacts τ U U' R y) :
    InBD T'.toDomSeq T'.L Ω' (τ.map y) ↔ InBD T.toDomSeq T.L Ω y := by
  obtain ⟨hyX, hsc, hscn, hbox, hRj⟩ := hfac
  set j := T.toDomSeq.sc y with hj
  obtain ⟨hbX, hbc, -, -⟩ := τ.block_agree hk hL U U' hyX hsc hscn R hbox hRj hRN hRN'
  have hodd : 2 * half T.L j + 1 = T.L ^ j := two_half_add_one T.L_odd _
  have hrad0 : (0 : ℤ) ≤ (radW (SequenceAverages.hS T) j : ℤ) := by positivity
  have hhalfR : (half T.L j : ℤ) ≤ (R : ℤ) := by omega
  have hhN : 2 * (half T.L j : ℤ) < (SequenceAverages.N0 T : ℤ) := by omega
  have hhN' : 2 * (half T.L j : ℤ) < (SequenceAverages.N0 T' : ℤ) := by omega
  have hkT : j ≤ T.k := T.toDomSeq.sc_le y
  have hkT' : j ≤ T'.k := by rw [hk]; exact hkT
  have hdM : T.L ^ j ∣ T.L ^ (T.mM + n + 1) := pow_dvd_pow _ hscn
  have hdN : T.L ^ j ∣ SequenceAverages.N0 T := by
    rw [SequenceAverages.N0_eq]; exact Dvd.dvd.mul_left (pow_dvd_pow _ (hkT.trans (Nat.le_add_left _ _))) _
  have hdN' : T.L ^ j ∣ SequenceAverages.N0 T' := by
    rw [SequenceAverages.N0_eq, hL]
    exact Dvd.dvd.mul_left (pow_dvd_pow _ (hkT'.trans (Nat.le_add_left _ _))) _
  have hmc : ∀ {x : Site (SequenceAverages.N0 T)}, x ∈ X → cen T.L j x ∈ X →
      τ.map (cen T.L j x) = cen T.L j (τ.map x) := fun hx hcx =>
    τ.map_cen hdM hdN hdN' hhN hodd hx hcx
  have hsc' : T'.toDomSeq.sc (τ.map y) = j := hsc
  -- the sites of the block of `y`: within `half` of `y`
  have hcenX : ∀ x : Site (SequenceAverages.N0 T), cen T.L j x = y → x ∈ X := fun x hx => by
    have hw : ∀ i, |(-(y i - x i).valMinAbs)| ≤ (half T.L j : ℤ) := fun i => by
      rw [abs_neg, ← hx]; exact abs_vma_cen_sub T.L j hodd hhN x i
    have e : x = ofs y (fun i => -(y i - x i).valMinAbs) := ofs_neg_vma y x
    rw [e]
    exact (hbox _ fun i => (hw i).trans hhalfR).1
  constructor
  · rintro ⟨hb', hblk'⟩
    have hb : bc _ y = y := τ.injOn hbX hyX (hbc.symm.trans hb')
    refine ⟨hb, fun x hx => ?_⟩
    have hx1 : cen T.L j x = y := hx
    have hxX := hcenX x hx1
    have hc : cen T.L j (τ.map x) = τ.map y := by
      rw [← hmc hxX (by rw [hx1]; exact hyX), hx1]
    have hx' := hblk' (τ.map x) ((congrArg₂ (fun a b => cen a b (τ.map x)) hL hsc').trans hc)
    obtain ⟨x₀, hx₀, he⟩ := hΩ' _ hx'
    rw [← τ.injOn (hΩX hx₀) hxX he]
    exact hx₀
  · rintro ⟨hb, hblk⟩
    refine ⟨hbc.trans (congrArg τ.map hb), fun x' hx' => ?_⟩
    have hx'' : cen T.L j x' = τ.map y :=
      ((congrArg₂ (fun a b => cen a b x') hL hsc').symm.trans hx')
    have hw0 : ∀ i, |(-(τ.map y i - x' i).valMinAbs)| ≤ (half T.L j : ℤ) := fun i => by
      rw [abs_neg, ← hx'']; exact abs_vma_cen_sub T.L j hodd hhN' x' i
    obtain ⟨w, hw_eq⟩ : ∃ w : Fin 4 → ℤ, w = (fun i => -(τ.map y i - x' i).valMinAbs) ∘ τ.σ := ⟨_, rfl⟩
    have hw : ∀ i, |w i| ≤ (half T.L j : ℤ) := by rw [hw_eq]; exact fun i => hw0 _
    have hxw := hbox w fun i => (hw i).trans hhalfR
    have hs1 : ∀ i, 2 * |w i| < (SequenceAverages.N0 T : ℤ) := fun i => by have := hw i; omega
    have hs2 : ∀ i, 2 * |w i| < (SequenceAverages.N0 T' : ℤ) := fun i => by have := hw i; omega
    have hτw : τ.map (ofs y w) = x' := by
      have e3 : w ∘ τ.σ.symm = fun i => -(τ.map y i - x' i).valMinAbs := by
        rw [hw_eq, Function.comp_assoc, Equiv.self_comp_symm, Function.comp_id]
      rw [τ.map_ofs hyX hxw.1 hs1 hs2, e3]
      exact (ofs_neg_vma _ x').symm
    have hcw : cen T.L j (ofs y w) = y := by
      have hcX : cen T.L j (ofs y w) ∈ X := by
        have h1 := abs_vma_cen_sub T.L j hodd hhN (ofs y w)
        have e := ofs_vma (ofs y w) (cen T.L j (ofs y w))
        rw [e, ofs_ofs]
        refine (hbox _ fun i => ?_).1
        rw [Pi.add_apply]
        have h2 := hw i
        have h3 := h1 i
        have h4 := abs_add_le (w i) ((cen T.L j (ofs y w) i - ofs y w i).valMinAbs)
        omega
      refine τ.injOn hcX hyX ?_
      rw [hmc hxw.1 hcX, hτw, hx'']
    rw [← hτw]
    exact hΩmap _ (hblk _ hcw)

/-- **The Green function `G'` of the sequence on the `0`-forms of `Ω` is carried by the transport on `Ω`** (see the
module documentation). -/
theorem Gp_seq_map [NeZero N] {GG : GaugeGroup N} (hG : GG.LieInput) (τ : GridMap T T' n X) (hk : T'.k = T.k)
    (hL : T'.L = T.L) {U : Config N (SequenceAverages.N0 T)} {U' : Config N (SequenceAverages.N0 T')}
    {Ω : Set (Site (SequenceAverages.N0 T))} {Ω' : Set (Site (SequenceAverages.N0 T'))} (hΩX : Ω ⊆ X)
    (hΩmap : ∀ x ∈ Ω, τ.map x ∈ Ω') (hΩ' : ∀ y ∈ Ω', ∃ x ∈ Ω, τ.map x = y) (R : ℕ)
    (hfac : ∀ y ∈ Ω, SeqFacts τ U U' R y)
    (hRN : 4 * (R : ℤ) < (SequenceAverages.N0 T : ℤ)) (hRN' : 4 * (R : ℤ) < (SequenceAverages.N0 T' : ℤ))
    (g : Site (SequenceAverages.N0 T) → Matrix (Fin N) (Fin N) ℂ) :
    τ.transportL Ω (SequenceOperators.Gp T hG (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) U 1 Ω g) =
      SequenceOperators.Gp T' hG (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) U' 1 Ω'
        (τ.transportL Ω g) := by
  refine τ.cinv_map_F0 hG hΩX hΩmap hΩ' (fun x hx v => ?_) g
  have ha : ((SequenceAverages.a0 T' : ℝ) : ℂ) = ((SequenceAverages.a0 T : ℝ) : ℂ) := by
    have he : eta T'.L T'.k = eta T.L T.k := by rw [hL, hk]
    unfold SequenceAverages.a0
    rw [he]
  refine (congrFun (LinearMap.congr_fun (SFBounds.DeltaP_eq T' U') _) _).trans
    (Eq.trans ?_ (congrFun (LinearMap.congr_fun (SFBounds.DeltaP_eq T U) _) _).symm)
  show (_ : ℂ) • (_ : Matrix (Fin N) (Fin N) ℂ) = (_ : ℂ) • (_ : Matrix (Fin N) (Fin N) ℂ)
  rw [ha]
  congr 1
  obtain ⟨hxX, hsc, hscn, hbox, hRj⟩ := hfac x hx
  exact seq_DeltaS_pt_gen τ hk hL U U' _ _ hxX hsc hscn R hbox
    (fun w hw => τ.transportL_piF0 hG _ v (hbox w hw).1) hRj hRN hRN'

/-- **`R_D` of the sequence under the transport on `Ω`**: `J_Ω R_D = R'_D J_Ω` (see the module documentation). -/
theorem RsD_transport_seq [NeZero N] {GG : GaugeGroup N} (hG : GG.LieInput) (τ : GridMap T T' n X) (hk : T'.k = T.k)
    (hL : T'.L = T.L) {U : Config N (SequenceAverages.N0 T)} {U' : Config N (SequenceAverages.N0 T')}
    {Ω : Set (Site (SequenceAverages.N0 T))} {Ω' : Set (Site (SequenceAverages.N0 T'))} (hΩX : Ω ⊆ X)
    (hΩmap : ∀ x ∈ Ω, τ.map x ∈ Ω') (hΩ' : ∀ y ∈ Ω', ∃ x ∈ Ω, τ.map x = y) (R : ℕ)
    (hfac : ∀ y ∈ Ω, SeqFacts τ U U' R y)
    (hRN : 4 * (R : ℤ) < (SequenceAverages.N0 T : ℤ)) (hRN' : 4 * (R : ℤ) < (SequenceAverages.N0 T' : ℤ))
    (g : Site (SequenceAverages.N0 T) → Matrix (Fin N) (Fin N) ℂ) :
    τ.transportL Ω (SFBounds.RsD T hG (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) U 1 Ω g) =
      SFBounds.RsD T' hG (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) U' 1 Ω'
        (τ.transportL Ω g) :=
  Rop_transport_seq hG τ hk hL U U' hΩX hΩmap hΩ'
    (fun y hy => inBD_iff_seq τ hk hL hΩX hΩmap hΩ' R hRN hRN' (hfac y hy)) R hfac hRN hRN'
    (Gp_seq_map hG τ hk hL hΩX hΩmap hΩ' R hfac hRN hRN')
    (fun g' z hz => Gp_supp T hG _ _ U 1 Ω g' hz) g

end GridMaps
end CoreLean
