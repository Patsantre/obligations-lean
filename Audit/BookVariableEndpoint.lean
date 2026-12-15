import Audit.BookVariablePath
namespace Obligations.Audit.BookVariable
open BookBeneficiary
open IndependentGuarantee.BeneficiaryLiability (Shares)
set_option maxRecDepth 8192
set_option maxHeartbeats 3000000

def start : Point := ⟨0,0⟩
variable (xs : List Point) (last : Point)

theorem interpolate (paid loss n b : Nat) (trace : scan start xs = some last)
    (before : last.reimbursed ≤ n) (after : n ≤ paid) :
    (∃ f, consistent paid loss xs f ∧ f n = b) ↔
      step last ⟨n,b⟩ ∧ step ⟨n,b⟩ ⟨paid,loss⟩ := by
  constructor
  · rintro ⟨f,⟨a,h,_⟩,eq⟩
    have mem : last ∈ anchors paid loss xs := by
      have m := (chain _ _ _ trace).1
      simp [start] at m
      simp [anchors,m]
      exact m.imp_right Or.inr
    have fin : f paid = loss := h ⟨paid,loss⟩ (by simp [anchors])
    have e := h _ mem
    have ab := a last.reimbursed n
    have ba := a n last.reimbursed
    have bc := a n paid
    have cb := a paid n
    simp only [step]
    omega
  · rintro ⟨l,u⟩
    have log : scan start (xs ++ [⟨n,b⟩,⟨paid,loss⟩]) = some ⟨paid,loss⟩ := by
      have append (p : Point) (ys zs : List Point) :
          scan p (ys ++ zs) = (scan p ys).bind (fun x => scan x zs) := by
        induction ys generalizing p with
        | nil => rfl
        | cons r rs ih => simp only [List.cons_append,scan]; split <;> simp [ih]
      rw [append,trace]
      simp [scan,l,u]
    have comp := (chain _ _ _ log).2.2
    have strong : compatible (anchors paid loss (⟨n,b⟩::xs)) := by
      have move (r : Point) (h : r ∈ anchors paid loss (⟨n,b⟩::xs)) :
          r ∈ start :: (xs ++ [⟨n,b⟩,⟨paid,loss⟩]) := by
        have join (ys zs : List Point) : r ∈ ys ++ zs ↔ r ∈ ys ∨ r ∈ zs := by
          induction ys with
          | nil => simp
          | cons q qs ih => simp [ih,or_assoc]
        simp [anchors,start,join] at h ⊢
        rcases h with e|e|e|e <;> simp [e]
      exact fun _ ha _ hb => comp _ (move _ ha) _ (move _ hb)
    let f := lower (anchors paid loss (⟨n,b⟩::xs))
    have h : extendsRows f _ := interpolates _ strong
    have rows : extendsRows f (anchors paid loss xs) := by
      intro r hr
      apply h
      simp [anchors] at hr ⊢
      rcases hr with e|e|e <;> simp [e]
    have a : allowed f := lower_allowed _
    exact ⟨f,⟨a,rows,admissible _ _ _ _ a rows⟩,h ⟨n,b⟩ (by simp [anchors])⟩
end Obligations.Audit.BookVariable
