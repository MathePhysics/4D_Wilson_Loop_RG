module

public import CoreLean.MW2f1
public import CoreLean.WilsonLoop.Core.VariationalCovariance
public import CoreLean.SecondEntry8

@[expose] public section

/-! # `lem:second-entry`, SE17: the block inverse of a proper family

The operation (2) of the proof of the lemma: the local operator `F_□ = 1_□(Σ_{ι ∈ I_□}𝒜_ι)1_□` is the compression of a
sum of terms of walks in `□̃^{32L}`, and `Γ_□` is its inverse on `S_□`; if the family `(𝒴_ι)` has the property (i), the
terms of `F_□` are equal at two quadruples related on a set containing `□̃^{32L}`, and so are `F_□` and `Γ_□`
(`seGam_biGam`). A term of the family of `(Y + 𝒵)^{-1}` (`biPK`) is formed from `Γ_□` at the cubes `(□, R_X)` of its
walk and from the terms `𝒜_κ` of the walks of its error terms; with `32L ≤ R_X + 9` all of these lie in the set of the
walk (`RWalk.X_mono_cubes`), and the family has the property (i) (`seProper_biPK`).
-/

open Set
open scoped Matrix.Norms.L2Operator Classical

noncomputable section

namespace CoreLean
namespace WalkFamilies

open Lattices SeqDom SequenceAverages SequenceIndex WalkLocal SFBounds BlockFormDirichlet WalkBridge PartitionUnity
  SequenceOperators CompressedInverse RetainedUnit ConcretePairing MultiscaleAverages RetainedGauge GridMaps

variable {N : ℕ} [NeZero N] {S : SeqDom} {hM : 12 ≤ S.L ^ S.mM} {hR : 12 * S.L ≤ S.R}
  {ΩD : Set (Tor (ellT S.L S.mT))} {hD : GridDirichlet S hM hR ΩD} [Fact (S.IsWide ΩD)] {RW : ℕ}
  {𝔔 : DomFamily (S := S) (hM := hM) (hR := hR) (N := N)} {Ok : Quad S N → Prop}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

omit [NeZero N] in
/-- **A walk whose cubes are cubes of another walk has its set in the set of the other.** -/
lemma RWalk.X_mono_cubes {ω ω' : RWalk hD RW} (h : ∀ c ∈ ω.cubes, c ∈ ω'.cubes) : ω.X ⊆ ω'.X := by
  intro y hy
  obtain ⟨c, hc, hy⟩ := mem_iUnion₂.mp hy
  exact mem_iUnion₂.mpr ⟨c, h c hc, hy⟩

variable {G : GaugeGroup N} (hG : G.LieInput)

omit [NeZero N] in
/-- **`Γ_□` of a proper family** is the same at two quadruples related on a set containing `□̃^{32L}`. -/
lemma seGam_biGam (γb : ℝ) {I : Type} {KY : I → Quad S N → (LBond S → Mat) →L[ℂ] (LBond S → Mat)}
    {ωY : I → RWalk hD RW} (hY : SEProper 𝔔 Ok ωY KY) {Y : Set (Site (SequenceAverages.N0 S))} {sq : Cube S hM hR}
    (hsq : enl sq (32 * S.L) ⊆ Y) {Φ Φ' : Quad S N} (hO : Ok Φ) (hO' : Ok Φ')
    (hΦ : Admissible hD RW 𝔔 Y Φ) (hΦ' : Admissible hD RW 𝔔 Y Φ') (hU : Φ'.U = Φ.U) (hJ : JAgree Y Φ Φ') :
    biGam hG hD RW γb KY ωY sq Φ' = biGam hG hD RW γb KY ωY sq Φ := by
  have eA : ∀ ι : Isq hD RW ωY sq, Aterm hD hG γb KY ι.1 Φ' = Aterm hD hG γb KY ι.1 Φ := by
    rintro ⟨ι | q, hι⟩
    · have hX : (ωY ι).X ⊆ Y := hι.trans hsq
      exact hY ι Φ Φ' hO hO' (seAdm_mono hX hΦ) (seAdm_mono hX hΦ') hU (hJ.mono hX)
    · rfl
  simp only [WalkFamilies.biGam, Γsh, Fsh, eA]

/-- **The family of `(Y + 𝒵)^{-1}` of a proper family is proper**, when `32L ≤ R_X + 9`. -/
theorem seProper_biPK {RX : ℕ} (hRXW : RX ≤ RW) (γb : ℝ) (hRX : 32 * S.L ≤ RX + 9) {I : Type}
    {KY : I → Quad S N → (LBond S → Mat) →L[ℂ] (LBond S → Mat)} {ωY : I → RWalk hD RW}
    (hY : SEProper 𝔔 Ok ωY KY) : SEProper 𝔔 Ok (biPW hD hRXW ωY) (biPK hG hD hRXW γb KY ωY) := by
  intro w Φ Φ' hO hO' hΦ hΦ' hU hJ
  -- the cubes of the walk
  have c1 : (w.1.1.1, RX) ∈ (biPW hD hRXW ωY w).cubes := List.mem_append_left _ (List.mem_singleton_self _)
  have cK : ∀ k ∈ w.1.2, ∀ c ∈ (biErrW hD hRXW ωY k).cubes, c ∈ (biPW hD hRXW ωY w).cubes := fun k hk c hc =>
    List.mem_append_right _ (List.mem_flatten.mpr ⟨_, List.mem_map.mpr ⟨k, hk, rfl⟩, hc⟩)
  have hsq : ∀ sq : Cube S hM hR, (sq, RX) ∈ (biPW hD hRXW ωY w).cubes →
      enl sq (32 * S.L) ⊆ (biPW hD hRXW ωY w).X := fun sq hc =>
    RWalk.enl_sub_X _ hc hRX
  have eG : ∀ sq : Cube S hM hR, (sq, RX) ∈ (biPW hD hRXW ωY w).cubes →
      biGam hG hD RW γb KY ωY sq Φ' = biGam hG hD RW γb KY ωY sq Φ := fun sq hc =>
    seGam_biGam hG γb hY (hsq sq hc) hO hO' hΦ hΦ' hU hJ
  -- the terms of the error walks
  have hk : ∀ k ∈ w.1.2, Aterm hD hG γb KY k.1.1 Φ' = Aterm hD hG γb KY k.1.1 Φ ∧
      biGam hG hD RW γb KY ωY k.1.2.1.1 Φ' = biGam hG hD RW γb KY ωY k.1.2.1.1 Φ := by
    intro k hkm
    have hcubes := errW_cubes (Awalk hD RW ωY) (Isq hD RW ωY) RX (biW1 hD RW RX hRXW) (fun _ => rfl) k
    refine ⟨?_, eG _ (cK k hkm _ (by rw [hcubes]; exact List.mem_append_right _ (List.mem_singleton_self _)))⟩
    have hX : (Awalk hD RW ωY k.1.1).X ⊆ (biPW hD hRXW ωY w).X := RWalk.X_mono_cubes fun c hc =>
      cK k hkm c (by rw [hcubes]; exact List.mem_append_left _ hc)
    rcases hι : k.1.1 with ι | q
    · rw [hι] at hX
      exact hY ι Φ Φ' hO hO' (seAdm_mono hX hΦ) (seAdm_mono hX hΦ') hU (hJ.mono hX)
    · rfl
  have key : ∀ l : List (ErrIdx (Awalk hD RW ωY) (Isq hD RW ωY) RX), (∀ k ∈ l, k ∈ w.1.2) →
      l.foldr (fun k T => (if k.1.2.2 then -((biHop hD k.1.2.1.1).comp ((restrBonds (biSsq hD k.1.2.1.1)).comp
        ((Aterm hD hG γb KY k.1.1 Φ').comp ((restrBonds (biSsq hD k.1.2.1.1)).comp
          ((biGam hG hD RW γb KY ωY k.1.2.1.1 Φ').comp (biHop hD k.1.2.1.1))))))
        else -(((Aterm hD hG γb KY k.1.1 Φ').comp (biHop hD k.1.2.1.1) -
          (biHop hD k.1.2.1.1).comp (Aterm hD hG γb KY k.1.1 Φ')).comp
            ((biGam hG hD RW γb KY ωY k.1.2.1.1 Φ').comp (biHop hD k.1.2.1.1)))).comp T)
        (ContinuousLinearMap.id ℂ (LBond S → Mat)) =
      l.foldr (fun k T => (if k.1.2.2 then -((biHop hD k.1.2.1.1).comp ((restrBonds (biSsq hD k.1.2.1.1)).comp
        ((Aterm hD hG γb KY k.1.1 Φ).comp ((restrBonds (biSsq hD k.1.2.1.1)).comp
          ((biGam hG hD RW γb KY ωY k.1.2.1.1 Φ).comp (biHop hD k.1.2.1.1))))))
        else -(((Aterm hD hG γb KY k.1.1 Φ).comp (biHop hD k.1.2.1.1) -
          (biHop hD k.1.2.1.1).comp (Aterm hD hG γb KY k.1.1 Φ)).comp
            ((biGam hG hD RW γb KY ωY k.1.2.1.1 Φ).comp (biHop hD k.1.2.1.1)))).comp T)
        (ContinuousLinearMap.id ℂ (LBond S → Mat)) := by
    intro l
    induction l with
    | nil => intro _; rfl
    | cons a t ih =>
      intro hl
      obtain ⟨hA, hG'⟩ := hk a (hl a List.mem_cons_self)
      simp only [List.foldr_cons]
      rw [hA, hG', ih fun s hs => hl s (List.mem_cons_of_mem _ hs)]
  show ((biHop hD w.1.1.1).comp ((biGam hG hD RW γb KY ωY w.1.1.1 Φ').comp (biHop hD w.1.1.1))).comp _ =
    ((biHop hD w.1.1.1).comp ((biGam hG hD RW γb KY ωY w.1.1.1 Φ).comp (biHop hD w.1.1.1))).comp _
  rw [eG _ c1, key w.1.2 fun k hk => hk]

end WalkFamilies
end CoreLean
