module

public import CoreLean.WilsonLoop.Core.OuterSecondEntry
public import CoreLean.WilsonLoop.Core.UncutWalks
public import CoreLean.LAJLocal
public import CoreLean.LADomGauge

/-!
# The potentials of the uncut walks read the matrices at the outer bonds

Core, `lem:component-weight`(iv), (v). The matrices `u_ι` of the terms act on the outer field at the first ends of the outer bonds only. So the invariance of the potentials needs
the relation between the matrices of two sets of data at these points only, and the relation between the second entries only at the interior bonds of `Y`.

* `ActStep.uncutPot_congr_outer`: the matrices.
* `ActStep.uncutPot_eq_of_transform`: the potentials for two sets of data which are transforms of each other.
-/

@[expose] public section

open Set
open scoped Matrix.Norms.L2Operator Classical

noncomputable section

namespace CoreLean

namespace WalkFamilies

open Lattices SeqDom SequenceAverages SequenceIndex WalkBridge WalkLocal PartitionUnity MultiscaleAverages
  RetainedGauge RetainedUnit SequenceOperators CompressedInverse ConcretePairing RetainedSmallField GridMaps
open CoreLean.WilsonLoop CoreLean.WilsonLoop.Cubes CoreLean.WilsonLoop.CubeGrid

variable {N : ℕ} [NeZero N]

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

set_option hygiene false in
local notation "TT" => walkSeq S n mw hmw hC

namespace ActStep

variable {G : GaugeGroup N} {hG : G.LieInput} {rM : ℝ} {F : ActNums} {S : SeqDom} {n : ℕ} {hj : n + 1 ≤ S.k}
  {mw : ℕ} {hmw : mw ≤ (oldSeq S n).mM} {hC : RetainedBaseCells (oldSeq S n) mw} {γ CD : ℝ}
  {ΩD : Set (Tor (ellT S.L S.mT))} [Fact (S.IsWide ΩD)] (A : ActStep hG rM F hj hmw hC ΩD γ CD) {Sb : Set (Bd S n)}
  {κc : Type*} {comp : LBond (TT) → κc} {Yc : κc → Set (Site (SequenceAverages.N0 (TT)))} {Y : Finset A.cubes.Idx}
  {b : A.outerI Sb → ℝ} (hb : IsWalkFamily G (dataKind (TT)) (dataKind (TT)) (F.dom G γ (T := TT) n (hM := A.hM) (hR := A.hR))
    (F.outerC (TT) CD) 0 (F.δI / 2 / 2) (A.outerω Sb) b (A.outerK Sb))

include hb

/-- **The potentials read the matrices `u_ι` at the first ends of the outer bonds in the set of the walk only.** -/
theorem uncutPot_congr_outer {Φ : Quad (TT) N} {Ψ : A.outerI Sb → Quad (TT) N}
    (h : ∀ ι X, (A.outerω Sb ι).dom A.cubes (S.L ^ n) = Y → (A.outerω Sb ι).X ⊆ Yc X →
      Admissible A.hD F.RW (F.dom G γ (T := TT) n (hM := A.hM) (hR := A.hR)) (A.outerω Sb ι).X (Ψ ι))
    {u u' : A.outerI Sb → Site (SequenceAverages.N0 (TT)) → (Matrix (Fin N) (Fin N) ℂ)ˣ}
    (eu : ∀ ι X, (A.outerω Sb ι).dom A.cubes (S.L ^ n) = Y → (A.outerω Sb ι).X ⊆ Yc X → ∀ c ∈ A.outerSet Sb, cm c ∈ (A.outerω Sb ι).X → u ι (cm c) = u' ι (cm c))
    (f : LBond (TT) → Mat) : A.uncutPot Sb comp Yc Y Φ Ψ u f = A.uncutPot Sb comp Yc Y Φ Ψ u' f := by
  refine congrArg (fun q : ℂ => -q) (Finset.sum_congr rfl fun c _ => congrArg (fun P : Mat => ntr (f c * P)) ?_)
  refine congrArg (fun q : Mat => (-(1 / 2) : ℂ) • q) (tsum_congr fun ι => ?_)
  obtain ⟨ι, hι⟩ := ι
  change A.uncutTerm Sb comp Yc (comp c) ι Φ (Ψ ι) (u ι) f c = A.uncutTerm Sb comp Yc (comp c) ι Φ (Ψ ι) (u' ι) f c
  by_cases hX : (A.outerω Sb ι).X ⊆ Yc (comp c)
  swap
  · rw [A.uncutTerm_of_not hX, A.uncutTerm_of_not hX]
  have hst := A.stay_isWalkFamily (comp := comp) (Yc := Yc) hb (comp c)
  have hΨ := h ι _ hι hX
  -- the inputs
  have hout : ∀ g g' : LBond (TT) → Mat, (∀ c' ∈ A.outerSet Sb, g c' = g' c') → A.stayK Sb comp Yc (comp c) ι (Ψ ι) g = A.stayK Sb comp Yc (comp c) ι (Ψ ι) g' :=
    fun g g' hg => by
      refine congrArg (restrBonds {c' | comp c' = comp c}) ?_
      change A.outerK Sb ι (Ψ ι) (restrBonds _ g) = A.outerK Sb ι (Ψ ι) (restrBonds _ g')
      rw [← A.outerK_restr ι (Ψ ι) (restrBonds _ g), ← A.outerK_restr ι (Ψ ι) (restrBonds _ g')]
      refine congrArg (A.outerK Sb ι (Ψ ι)) (funext fun c' => ?_)
      simp only [restr_apply]
      exact ite_congr rfl (fun h1 => ite_congr rfl (fun _ => hg c' h1) fun _ => rfl) fun _ => rfl
  have hin : ∀ g g' : LBond (TT) → Mat, (∀ c' ∈ A.outerSet Sb, cm c' ∈ (A.outerω Sb ι).X → g c' = g' c') →
      A.stayK Sb comp Yc (comp c) ι (Ψ ι) g = A.stayK Sb comp Yc (comp c) ι (Ψ ι) g' := fun g g' hg => by
    rw [hst.reads_last ι (Ψ ι) hΨ g, hst.reads_last ι (Ψ ι) hΨ g']
    refine hout _ _ fun c' h1 => ?_
    show (if cm c' ∈ _ then g c' else 0) = if cm c' ∈ _ then g' c' else 0
    split_ifs with h2
    · exact hg c' h1 (enl4_sub_X _ (A.outerω Sb ι).last_mem h2)
    · rfl
  unfold uncutTerm
  rw [hin _ (fun c' => Ad (u' ι (cm c'))⁻¹ (f c')) fun c' h1 h2 => by rw [eu ι _ hι hX c' h1 h2]]
  by_cases hc : c ∈ A.outerSet Sb ∧ cm c ∈ (A.outerω Sb ι).X
  · rw [eu ι _ hι hX c hc.1 hc.2]
  · have h0 : ∀ g, A.stayK Sb comp Yc (comp c) ι (Ψ ι) g c = 0 := fun g => by
      by_cases h1 : c ∈ A.outerSet Sb
      · exact norm_le_zero_iff.1 ((hst.norm_apply_le A.hRM ι hΨ g c).trans
          (by unfold termSize; rw [ite_eq_right fun h => hc ⟨h1, enl4_sub_X _ (A.outerω Sb ι).first_mem h⟩]))
      · change restrBonds {c' | comp c' = comp c} (A.outerK Sb ι (Ψ ι) _) c = 0
        rw [restr_apply, A.outerK_off ι (Ψ ι) _ h1, ite_self]
    rw [h0]
    simp only [Ad, mul_zero, zero_mul]

/-- **The potentials for two sets of data which are transforms of each other** (see the module documentation). The quadruples `Φ` and `Φ'` have configurations which are
transforms by `s` on a set `W` in which the bonds of the sets of the uncut walks are interior, and second entries which are transforms by `s` at the interior bonds of these sets. -/
theorem uncutPot_eq_of_transform (hRX : 32 * S.L ≤ F.RX + 9) (hle : G.carrier ≤ G.complexified) {Φ Φ' : Quad (TT) N} {Ψ Ψ' : A.outerI Sb → Quad (TT) N}
    {u u' : A.outerI Sb → Site (SequenceAverages.N0 (TT)) → (Matrix (Fin N) (Fin N) ℂ)ˣ} {s : Site (SequenceAverages.N0 (TT)) → (Matrix (Fin N) (Fin N) ℂ)ˣ}
    (hs : ∀ x, s x ∈ G.carrier) (hO : VOk G Φ) (hO' : VOk G Φ') (hΦ : A.AdmOn Y Φ) (hΦ' : A.AdmOn Y Φ') {W : Set (Site (SequenceAverages.N0 (TT)))}
    (hW : ∀ μ x, x ∈ A.uncutSet Sb Yc Y → x + unit _ μ ∈ A.uncutSet Sb Yc Y → IsInteriorBond (TT) W μ x)
    (hWU : ∀ ν y, y ∈ W → y + unit _ ν ∈ W → Φ'.U ν y = (Φ.gauge s).U ν y) (hJ : JAgree (A.uncutSet Sb Yc Y) (Φ.gauge s) Φ')
    (h : ∀ ι X, (A.outerω Sb ι).dom A.cubes (S.L ^ n) = Y → (A.outerω Sb ι).X ⊆ Yc X →
      Admissible A.hD F.RW (F.dom G γ (T := TT) n (hM := A.hM) (hR := A.hR)) (A.outerω Sb ι).X (Ψ ι))
    (h' : ∀ ι X, (A.outerω Sb ι).dom A.cubes (S.L ^ n) = Y → (A.outerω Sb ι).X ⊆ Yc X →
      Admissible A.hD F.RW (F.dom G γ (T := TT) n (hM := A.hM) (hR := A.hR)) (A.outerω Sb ι).X (Ψ' ι))
    (v' : A.outerI Sb → Site (SequenceAverages.N0 (TT)) → (Matrix (Fin N) (Fin N) ℂ)ˣ) (hv' : ∀ ι x, v' ι x ∈ G.complexified)
    (eΨ : ∀ ι X, (A.outerω Sb ι).dom A.cubes (S.L ^ n) = Y → (A.outerω Sb ι).X ⊆ Yc X → ((Ψ ι).gauge (v' ι)).EqOn (Ψ' ι) (A.outerω Sb ι).X)
    (eu : ∀ ι X, (A.outerω Sb ι).dom A.cubes (S.L ^ n) = Y → (A.outerω Sb ι).X ⊆ Yc X → ∀ c ∈ A.outerSet Sb, cm c ∈ (A.outerω Sb ι).X →
      s (cm c) * u ι (cm c) * (v' ι (cm c))⁻¹ = u' ι (cm c))
    {f f' : LBond (TT) → Mat} (hf : ∀ c, cm c ∈ A.uncutSet Sb Yc Y → f' c = Ad (s (cm c)) (f c)) :
    A.uncutPot Sb comp Yc Y Φ' Ψ' u' f' = A.uncutPot Sb comp Yc Y Φ Ψ u f := by
  have hself : ∀ (Θ : Quad (TT) N) X₀, Θ.EqOn Θ X₀ := fun Θ X₀ => ⟨fun _ _ => rfl, fun _ _ _ _ => ⟨rfl, rfl⟩, fun _ _ _ _ _ _ _ => rfl⟩
  -- the transform of `Φ` with the configuration of `Φ'`
  let Φ₂ : Quad (TT) N := ⟨Φ'.U, (Φ.gauge s).K, (Φ.gauge s).ψ, (Φ.gauge s).p⟩
  have eΦ : (Φ.gauge s).EqOn Φ₂ (A.uncutSet Sb Yc Y) := ⟨fun _ _ => rfl, fun μ x hx hx' => ⟨(hWU μ x (hW μ x hx hx').1.1 (hW μ x hx hx').1.2).symm, rfl⟩, fun _ _ _ _ _ _ _ => rfl⟩
  have hΦs : A.AdmOn Y (Φ.gauge s) := admissible_QGamXT_gauge hG hle hs hΦ
  have hΦ₂ : Admissible A.hD F.RW (F.dom G γ (T := TT) n (hM := A.hM) (hR := A.hR)) (A.uncutSet Sb Yc Y) Φ₂ :=
    GridMaps.admissible_of_eqOn A.loc eΦ (hΦs.mono A.uncutSet_subset)
  have hO₂ : VOk G Φ₂ := ⟨hO'.1, fun μ ν x => by
    show Ad (s x) _ = -Ad (s x) _
    rw [hO.2 μ ν x, Ad_neg]⟩
  have hJ₂ : JAgree (A.uncutSet Sb Yc Y) Φ₂ Φ' := fun μ x hx => by
    obtain ⟨ν, hν⟩ := exists_ne μ
    have h1 := (hx ν hν).1
    exact (hJ μ x hx).trans (quadJ_congr_interior (Φ := Φ.gauge s) (Φ' := Φ₂) (hW μ x h1.1 h1.2.2.1) hWU rfl rfl rfl).symm
  rw [A.uncutPot_eq_of_jAgree hRX hO₂ hO' hΦ₂ (hΦ'.mono A.uncutSet_subset) rfl hJ₂ Ψ' u' f',
    A.uncutPot_congr_outer hb h' (u' := fun ι x => s x * u ι x * (v' ι x)⁻¹) (fun ι X h1 h2 c h3 h4 => (eu ι X h1 h2 c h3 h4).symm) f',
    A.uncutPot_congr hb hΦ₂ h' (hself _ _) (fun _ _ _ _ => hself _ _) (fun _ _ _ _ _ _ => rfl) hf]
  exact A.uncutPot_eq_of_eqOn_gauge hb (hΦ.mono A.uncutSet_subset) h s (fun x => hle (hs x)) (hΦs.mono A.uncutSet_subset) v' hv'
    (fun ι X h1 h2 => GridMaps.admissible_of_eqOn A.loc (Quad.EqOn.symm (eΨ ι X h1 h2)) (h' ι X h1 h2)) eΦ eΨ (fun _ _ _ _ _ _ => rfl) f

end ActStep

end WalkFamilies

end CoreLean

end
