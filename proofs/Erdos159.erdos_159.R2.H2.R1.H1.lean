import OMAReductions.R_Erdos159_erdos_159_R2_H2_R1

-- Credit: @AmfixXx
import Mathlib.Analysis.SpecialFunctions.Pow.Real

open Finset SimpleGraph
open scoped Classical
namespace Core159

theorem peel {V : Type} (G : SimpleGraph V) (d : ℕ) (s : Finset V) :
    ∃ core ⊆ s, ∃ I ⊆ s, G.IsIndepSet (I : Set V) ∧
      s.card ≤ core.card + I.card * d ∧
      ∀ v ∈ core, d ≤ (core.filter (G.Adj v)).card := by
  classical
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    by_cases ok : ∀ v ∈ s, d ≤ (s.filter (G.Adj v)).card
    · exact ⟨s, Subset.rfl, ∅, empty_subset _, by simp, by simp, ok⟩
    push Not at ok
    obtain ⟨v,hv,hlt⟩ := ok
    let drop := insert v (s.filter (G.Adj v))
    let t := s \ drop
    have ht : t ⊆ s := sdiff_subset
    have hnv : v ∉ t := by simp [t,drop]
    have hvs : t ⊂ s := Finset.ssubset_iff_subset_ne.mpr
      ⟨ht, fun h => hnv (h ▸ hv)⟩
    obtain ⟨core,hc,I,hi,ind,bound,degree⟩ := ih t hvs
    refine ⟨core,hc.trans ht,insert v I,insert_subset hv (hi.trans ht),?_,?_,degree⟩
    · intro x hx y hy hxy
      have hh (w : V) (hw : w ∈ I) : ¬ G.Adj v w := by
        have hw' := mem_sdiff.mp (hi hw)
        exact fun ha => hw'.2 (mem_insert_of_mem (mem_filter.mpr ⟨hw'.1,ha⟩))
      change x ∈ insert v I at hx
      change y ∈ insert v I at hy
      rcases Finset.mem_insert.mp hx with rfl | hxI
      · rcases Finset.mem_insert.mp hy with rfl | hyI
        · exact G.irrefl
        · exact hh _ hyI
      · rcases Finset.mem_insert.mp hy with rfl | hyI
        · exact fun ha => hh _ hxI ha.symm
        · exact ind hxI hyI hxy
    · have hdrop : drop ⊆ s := insert_subset hv (filter_subset _ _)
      have hd : drop.card ≤ d := (card_insert_le _ _).trans (by omega)
      have he := card_sdiff_add_card_eq_card hdrop
      have hnvi : v ∉ I := fun h => hnv (hi h)
      rw [card_insert_of_notMem hnvi, add_mul, one_mul]
      change t.card + drop.card = s.card at he
      omega

theorem core (n m d : ℕ) (G : SimpleGraph (Fin m)) (_ : 1 ≤ n)
    (h4 : ¬ (cycleGraph 4).IsContained G) (h3 : G.CliqueFree 3)
    (hind : ¬ (completeGraph (Fin n)).IsContained Gᶜ) :
    ∃ (k : ℕ) (H : SimpleGraph (Fin k)),
      m ≤ k + n*d ∧ (¬ (cycleGraph 4).IsContained H) ∧ H.CliqueFree 3 ∧
      (¬ (completeGraph (Fin n)).IsContained Hᶜ) ∧
      (∀ v : Fin k, d ≤ (Finset.univ.filter (H.Adj v)).card) := by
  classical
  obtain ⟨S,_,I,_,hi,hm,hd⟩ := peel G d Finset.univ
  have ci : I.card ≤ n := by
    by_contra! h
    obtain ⟨J,hJI,hJ⟩ := exists_subset_card_eq h.le
    have hc : Gᶜ.IsNClique n J :=
      ⟨(isClique_compl (G := G)).mpr (fun x hx y hy => hi (hJI hx) (hJI hy)),hJ⟩
    exact hind ((not_cliqueFree_iff_top_isContained n).mp hc.not_cliqueFree)
  let e := (Finset.equivFinOfCardEq (rfl : S.card = S.card)).symm
  let f : Fin S.card ↪ Fin m :=
    e.toEmbedding.trans ⟨Subtype.val, Subtype.val_injective⟩
  let H := G.comap f
  have hgh : H ⊑ G := (SimpleGraph.Embedding.comap f G).isContained
  have hgc : Hᶜ ⊑ Gᶜ := (SimpleGraph.Embedding.complEquiv (SimpleGraph.Embedding.comap f G)).isContained
  refine ⟨S.card,H,?_,fun h => h4 (h.trans hgh),?_,fun h => hind (h.trans hgc),?_⟩
  · have hh : m ≤ S.card + I.card*d := by simpa using hm
    exact hh.trans (Nat.add_le_add_left (Nat.mul_le_mul_right d ci) _)
  · by_contra! hc
    exact (not_cliqueFree_iff_top_isContained 3).mpr (((not_cliqueFree_iff_top_isContained 3).mp hc).trans hgh) h3
  · intro v
    have eq : (Finset.univ.filter (H.Adj v)).card = (S.filter (G.Adj (f v))).card := by
      apply Finset.card_bij (fun i _ => f i)
      · intro i hi
        exact mem_filter.mpr ⟨(e i).2, (mem_filter.mp hi).2⟩
      · intro i hi j hj hij
        exact f.injective hij
      · intro w hw
        obtain ⟨ws,ha⟩ := mem_filter.mp hw
        let j := e.symm ⟨w,ws⟩
        have hj : f j = w := congrArg Subtype.val (e.apply_symm_apply ⟨w,ws⟩)
        exact ⟨j,mem_filter.mpr ⟨mem_univ _,by simpa [H, SimpleGraph.comap_adj, hj] using ha⟩,hj⟩
    have hh := hd (f v) (e v).2
    rw [← eq] at hh
    exact hh

end Core159

theorem OMA.solution : OMA.R_Erdos159_erdos_159_R2_H2_R1.H1 := Core159.core
