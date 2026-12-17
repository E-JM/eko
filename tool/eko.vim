" Vim syntax file
" Language:     Eko
" Maintainer:   erxat
" Filenames:    *.eko
" Last Change:  2026-12-08
" License:      Vim (see :h license)
" Spec:         ~/Work/eko/design
"
" The surface is the new design, not the M0-M7 grammar in spec/:
"   README.md    modules, static parameters, effects, dict / set
"   tour.eko     bindings, structs, sum types, generics, functions, containers,
"                operators, Char / String, control flow, var bindings
"   types.eko    kind, newtype / opaque / alias, where, variance, UFCS
"   effects.eko  effect arrows, ? polymorphism, <- early return, resources
"   extern.eko   extern declarations, promises and capabilities
"
" Highlights are purely lexical: declarations are recognised by their line
" shape, not by a type checker.

if exists("b:current_syntax")
  finish
endif

let s:cpo_save = &cpo
set cpo&vim

syn case match

" ── Keywords ──────────────────────────────────────────────────────
" if / else / case are expressions; var introduces a mutable binding.
" import / as and the declaration keywords are matched as words.  type,
" opaque, alias, dim, test and extern are also keywords in the design.
syn keyword ekoConditional if else case
syn keyword ekoStatement   var
syn keyword ekoInclude     import as
syn keyword ekoBoolean     True False
syn keyword ekoKeyword     pub where type opaque alias dim test
syn keyword ekoExtern      extern

" ── Identifiers ─────────────────────────────────────────────────────
" Use-site names.  Later rules (bindings, calls, fields, declarations)
" claim the names they own; keywords keep priority over every match.
syn match ekoIdentifier '\v<[a-z_]\w*>'

" ── Bindings (tour.eko binding section) ─────────────────────────────
" `name: T = v`, `name := v`, `name = v`, `name += v`, `name <- v`,
" and `var name`.  A binding name is a lower-case word in value position;
" the lookbehind keeps the match on the name itself, so a leading `pub`
" or `var` keyword cannot swallow the whole item.  Names after commas
" are still ordinary identifiers; the comma-list cases are covered by
" the generic Identifier rule above.
syn match ekoBinding '\%(^\s*\%(pub\s\+\)\?\)\@<=\<[a-z_]\w*\>\ze\s*:'
syn match ekoBinding '\%(^\s*\%(pub\s\+\)\?\)\@<=\<[a-z_]\w*\>\ze\s*:='
syn match ekoBinding '\%(^\s*\%(pub\s\+\)\?\)\@<=\<[a-z_]\w*\>\ze\s*\%([+\-*/%]\?=\%(=\)\@!\)'
syn match ekoBinding '\%(^\s*\%(pub\s\+\)\?\)\@<=\<[a-z_]\w*\>\ze\s*<-'
syn match ekoBinding '\%(\<var\s\+\)\@<=\<[a-z_]\w*\>'

" ── Types and prelude names ────────────────────────────────────────
" Built-in types, capabilities, stdlib error types, and the Type kind.
" `Some` / `None` / `Ok` / `Err` are constructors; user types and
" constructors are any other PascalCase name.
syn keyword ekoBuiltinType Bool Char String Int Float Option Result
syn keyword ekoBuiltinType File Scope Join Test Type Range
syn keyword ekoCapability  Out In Fs Spawn Clock Random Env
syn keyword ekoErrorType   IntErr FloatErr CharErr FsErr MsgErr ThreadErr
syn keyword ekoConstraint  Eq Hash Show Share
syn keyword ekoConstructor Some None Ok Err
syn match ekoType '\v<_*[A-Z]\w*>'

" ── Calls and members ───────────────────────────────────────────────
" A lower-case name before `(` is a call or a definition; a member
" without a call is a field.  The field rule comes first and the call
" rule after it, so `x.f(` is a function and `x.f` is a field.
syn match ekoField        '\%(\.\.\)\@<!\%(\.\)\@<=\<[a-z_]\w*\>'
syn match ekoFunctionCall '\v<\zs<[a-z_]\w*>\ze\s*\('

" Prelude functions with a stable meaning; a dot means member, not this.
syn match ekoBuiltin '\%(\.\)\@<!\<\%(abort\|assert\|assert_eq\|assert_ne\|show\|inspect\|panic\)\>'

" ── Declarations ────────────────────────────────────────────────────
" Type names carry optional static parameters before the slot word:
" `Tree<a>: type`, `PositiveInt: opaque type`, `Speed: dim`.
syn match ekoTypeDeclName '\%(^\s*\%(pub\s\+\)\?\)\@<=\<[A-Z]\w*\>\ze\%(<[^>]*>\)\?\s*:\s*\%(opaque\s\+\)\?\%(type\|alias\|dim\)\>'

" `test_x: test = ...`; tests are not exported.
syn match ekoTestName '\%(^\s*\)\@<=\<test_[a-z0-9_]*\>\ze\s*:\s*test\>'

" `name<...>: (params) ...` is a function definition.  A named
" parameter (a top-level `:` inside the parens) or an effect arrow
" after the closing paren distinguishes it from a tuple annotation on
" a value (`tup: (Int, Int, Int) = ...`).
syn match ekoFunctionDef '\%(^\s*\%(pub\s\+\)\?\)\@<=\<[a-z_]\w*\>\ze\%(<[^>]*>\)\?\s*:\s*(\%([^(){}]\|([^(){}]*)\|{[^(){}]*}\)*:'
syn match ekoFunctionDef '\%(^\s*\%(pub\s\+\)\?\)\@<=\<[a-z_]\w*\>\ze\%(<[^>]*>\)\?\s*:\s*(\%([^(){}]\|([^(){}]*)\|{[^(){}]*}\)*)\s*\%(!?\~>\|!?->\|!\~>\|!->\|?\~>\|?->\|\~>\|->\)'

" `Type.member<...>: ...` is a method declaration.  The owner stays a
" type; only the member name is claimed.
syn match ekoMemberDef '\%(^\s*\%(pub\s\+\)\?\<[A-Z]\w*\>\s*\.\s*\)\@<=\<[a-z_]\w*\>\ze\%(<[^>]*>\)\?\s*:'

" ── Imports (README 2.9) ───────────────────────────────────────────
" `import geometry.vector as vec` and
" `import geometry.vector {Vec2, norm}`.  The path keeps its dots
" together; selective names use the normal Type / Identifier rules.
syn match ekoModule '\%(^\s*import\s\+\)\@<=[a-z_]\w*\%(\.[a-z_]\w*\)*'
syn match ekoImportAlias '\%(\<as\s\+\)\@<=[a-z_]\w*'

" ── Wildcard ────────────────────────────────────────────────────────
syn match ekoWildcard '\v<_\ze%(\W|$)'

" ── Numeric literals ────────────────────────────────────────────────
" Int is arbitrary precision; Float has a decimal point or an exponent.
" Hex / binary spellings are kept for compatibility with older files.
syn match ekoInt   '\v<[0-9][0-9_]*>'
syn match ekoFloat '\v<[0-9][0-9_]*\.[0-9][0-9_]*%([eE][+-]?[0-9]+)?>'
syn match ekoFloat '\v<[0-9][0-9_]*[eE][+-]?[0-9]+>'
syn match ekoHex   '\v<0x[0-9a-fA-F_]+>'
syn match ekoBin   '\v<0b[01_]+>'

" ── Operators ───────────────────────────────────────────────────────
" Single-character operators first, then the longer spellings, then the
" arrows, so the longest token wins at a shared start.
syn match ekoPunct    display '[]()[,;.:{}]'
syn match ekoOperator display '[-+*/%<>=|^!?~]'
syn match ekoOperator display ':=\|&&\|||\|==\|!=\|<=\|>=\|++\|+=\|<:\|\.\.=\|\.\.'
syn match ekoVariadic display '\.\.\.'
" Effects: -> pure, ~> panic, !-> world, !~> both, and the ? forms.
syn match ekoArrow display '!?\~>\|!?->\|!\~>\|!->\|?\~>\|?->\|\~>\|->'
" <- is early return for Option / Result, not a binding arrow.
syn match ekoEarlyReturn display '<-'

" `#{...}` opens a set / dict literal.  Only the # is claimed here; the
" brace region below pairs the braces and parses the elements.
syn match ekoHash display '#\ze{'

" ── Strings, chars, interpolation ───────────────────────────────────
" Escapes are contained matches so that `\{` is a literal brace and the
" braces of `\u{...}` do not open an interpolation.  An unescaped `{`
" always starts interpolation now, including "{ name }"; literal `{`
" is written `\{`.
syn match ekoEscape '\\\%(u{[0-9a-fA-F]\{1,6}}\|[nrt\\"''/{}]\)' contained
syn cluster ekoExpr contains=ekoString,ekoChar,ekoConditional,ekoStatement,
  \ ekoBoolean,ekoBuiltin,ekoBuiltinType,ekoCapability,ekoErrorType,
  \ ekoConstraint,ekoConstructor,ekoType,ekoFunctionCall,
  \ ekoField,ekoIdentifier,ekoBinding,ekoInt,ekoFloat,ekoHex,ekoBin,
  \ ekoWildcard,ekoOperator,ekoPunct,ekoArrow,ekoEarlyReturn,ekoHash,
  \ ekoVariadic,ekoExtern,ekoExternAttr,ekoVariance,ekoKeyword
syn region ekoString start=+"+ skip=+\\\\\|\\"+ end=+"+
  \ contains=ekoEscape,ekoInterpolation oneline
syn region ekoChar start=+'+ skip=+\\\\\|\\'+ end=+'+ contains=ekoEscape oneline
" A brace region pairs records, dict / set literals and pattern records.
" Nested braces are counted both at top level and inside interpolation.
syn region ekoBraces matchgroup=ekoPunct start=+{+ end=+}+
  \ contains=@ekoExpr,ekoBraces,ekoComment,ekoDocComment
" Interpolation is a brace region too, but uses its own matchgroup.  The
" contained expression may itself contain strings, chars and records.
syn region ekoInterpolation matchgroup=ekoInterpolationBrace start=+{+ end=+}+
  \ contained oneline contains=ekoEscape,@ekoExpr,ekoBraces

" ── Extern attributes (extern.eko) ─────────────────────────────────
" Promises after `extern "link"`: pure / noabort / borrow / retain /
" reentrant.  They are ordinary words elsewhere, but rare enough that a
" lexical highlight is useful.
syn match ekoExternAttr '\<\%(pure\|noabort\|borrow\|retain\|reentrant\)\>'

" ── Variance markers (types.eko) ───────────────────────────────────
" `out a` / `in a` only in a static parameter list; `out: Out` is a
" record field, and the lookahead avoids claiming it.
syn match ekoVariance '\<\%(out\|in\)\ze\s\+[a-z_]\w*\s*[,>:]'

" ── Comments ────────────────────────────────────────────────────────
" Defined last so `//` wins over division.  `///` is a doc comment.
syn match ekoComment    '//.*$'
syn match ekoDocComment '///.*$'

" ── Default highlighting ────────────────────────────────────────────
hi def link ekoComment            Comment
hi def link ekoDocComment         Comment
hi def link ekoConditional        Conditional
hi def link ekoStatement          Statement
hi def link ekoInclude            Include
hi def link ekoBoolean            Boolean
hi def link ekoKeyword            Keyword
hi def link ekoExtern             Keyword
hi def link ekoExternAttr         Keyword
hi def link ekoBuiltinType        Type
hi def link ekoCapability         Type
hi def link ekoErrorType          Type
hi def link ekoConstraint         Type
hi def link ekoConstructor        Type
hi def link ekoType               Type
hi def link ekoBuiltin            Function
hi def link ekoFunctionCall       Function
hi def link ekoField              Identifier
hi def link ekoIdentifier         Identifier
hi def link ekoBinding            Identifier
hi def link ekoTypeDeclName       Type
hi def link ekoTestName           Function
hi def link ekoFunctionDef        Function
hi def link ekoMemberDef          Function
hi def link ekoVariance           Keyword
hi def link ekoModule             Include
hi def link ekoImportAlias        Identifier
hi def link ekoWildcard           Special
hi def link ekoInt                Number
hi def link ekoFloat              Float
hi def link ekoHex                Number
hi def link ekoBin                Number
hi def link ekoString             String
hi def link ekoInterpolationBrace Special
hi def link ekoEscape             Special
hi def link ekoChar               String
hi def link ekoPunct              Delimiter
hi def link ekoOperator           Operator
hi def link ekoArrow              Operator
hi def link ekoEarlyReturn        Statement
hi def link ekoHash               Special
hi def link ekoVariadic           Special

" ── Doc comment italics ─────────────────────────────────────────────
" Keep `///` in the comment colour but italic, so it is distinguishable
" from `//` without colliding with Type: themes like tokyonight give
" Special (and therefore SpecialComment) the same fg as Type.  A
" `hi def link` cannot add the italic, so build the group from Comment
" and re-apply it after every colorscheme change (Omarchy hot-reloads
" themes with `hi clear`).
function! s:EkoDocCommentHl() abort
  let l:hl = nvim_get_hl(0, {'name': 'Comment', 'link': v:false})
  let l:hl.italic = v:true
  call nvim_set_hl(0, 'ekoDocComment', l:hl)
endfunction

augroup eko_doc_comment
  autocmd!
  autocmd ColorScheme * call s:EkoDocCommentHl()
  autocmd VimEnter     * call s:EkoDocCommentHl()
augroup END
call s:EkoDocCommentHl()

let &cpo = s:cpo_save
unlet s:cpo_save

let b:current_syntax = "eko"

" vim: set et sw=2 sts=2 :
