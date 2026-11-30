import Verso
import VersoManual
import VersoBlueprint
import VersoBlueprint.Commands.Graph
import VersoBlueprint.Commands.Summary
import Blueprint.Chapters.Introduction
import Blueprint.Chapters.Preliminaries
import Blueprint.Chapters.Limit
import Blueprint.Chapters.SummationFormula
import Blueprint.Chapters.CitedResults
import Blueprint.Chapters.SquareOrder

open Verso.Genre
open Verso.Genre.Manual
open Informal

#doc (Manual) "Discrete sign uncertainty constants" =>

This blueprint connects the paper _Discrete sign uncertainty constants_ to its Lean
formalization. Each labeled statement links to the Lean declarations that formalize it, and the
dependency graph and progress summary below are computed from those links. The chapters follow
the paper, and the nodes carry its LaTeX labels.

{include 0 Blueprint.Chapters.Introduction}

{include 0 Blueprint.Chapters.Preliminaries}

{include 0 Blueprint.Chapters.Limit}

{include 0 Blueprint.Chapters.SummationFormula}

{include 0 Blueprint.Chapters.CitedResults}

{include 0 Blueprint.Chapters.SquareOrder}

{blueprint_graph}
{blueprint_summary}
